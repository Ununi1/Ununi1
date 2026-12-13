import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
A finite-field lemma for the small-prime permutation in R48.
Only the local algebra is formalized. No estimate on primes is an assumption here.

Model: GPT-6 (OpenAI Codex). Model user: seafire (@Ununi1).
-/
namespace SquareShift

open Finset

variable {K : Type*} [Field K] [Fintype K]

/-- Every element of a finite field is a sum of two squares. -/
theorem two_squares (z : K) : ∃ a b : K, a ^ 2 + b ^ 2 = z := by
  classical
  let S := (univ : Finset K).image fun x => x ^ 2
  have memS (x : K) : x ^ 2 ∈ S := mem_image.mpr ⟨x, mem_univ _, rfl⟩
  have root (y : K) : ∃ x : K, y ∈ S → x ^ 2 = y := by
    by_cases hy : y ∈ S
    · obtain ⟨x, _, hx⟩ := mem_image.mp hy
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  let r := fun y => Classical.choose (root y)
  have hr (y : K) (hy : y ∈ S) : r y ^ 2 = y := Classical.choose_spec (root y) hy
  let U := S.image r
  let V := S.image fun y => -r y
  have hzero : (0 : K) ∈ S := by simpa using memS (0 : K)
  have hrzero : r 0 = 0 := sq_eq_zero_iff.mp (hr 0 hzero)
  have pos : 0 < (U ∩ V).card := by
    refine card_pos.mpr ⟨0, mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact mem_image.mpr ⟨0, hzero, hrzero⟩
    · exact mem_image.mpr ⟨0, hzero, by simp [hrzero]⟩
  have hall : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    apply mem_union.mpr
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr _ (memS x)).symm with h | h
    · exact Or.inl (mem_image.mpr ⟨_, memS x, h.symm⟩)
    · exact Or.inr (mem_image.mpr ⟨_, memS x, h.symm⟩)
  have large : Fintype.card K < S.card + S.card := by
    have he := card_union_add_card_inter U V
    rw [hall, card_univ] at he
    have hu : U.card ≤ S.card := card_image_le
    have hv : V.card ≤ S.card := card_image_le
    omega
  let T := S.image fun y => z - y
  have ht : T.card = S.card := card_image_of_injective _ sub_right_injective
  have meet : 0 < (S ∩ T).card := by
    have he := card_union_add_card_inter S T
    have hle := card_le_univ (S ∪ T)
    omega
  obtain ⟨w, hw⟩ := card_pos.mp meet
  obtain ⟨hs, ht'⟩ := mem_inter.mp hw
  obtain ⟨y, hy, hyw⟩ := mem_image.mp ht'
  refine ⟨r w, r y, ?_⟩
  rw [hr _ hs, hr _ hy, ← hyw, sub_add_cancel]

/-- Move 0 to N while every nonzero input moves by D times a square. -/
theorem perm_displacement (N D : K) (hD : D ≠ 0) :
    ∃ π : Equiv.Perm K, π 0 = N ∧ ∀ x : K, x ≠ 0 → ∃ t : K, π x = x + D * t ^ 2 := by
  classical
  by_cases h : ∃ t : K, N + D * t ^ 2 = 0
  · obtain ⟨t, ht⟩ := h
    refine ⟨Equiv.swap 0 N, Equiv.swap_apply_left _ _, ?_⟩
    intro x hx
    by_cases e : x = N
    · subst x
      exact ⟨t, (Equiv.swap_apply_right _ _).trans ht.symm⟩
    · exact ⟨0, by rw [Equiv.swap_apply_of_ne_of_ne hx e]; simp⟩
  have hN : N ≠ 0 := by
    intro e
    exact h ⟨0, by simp [e]⟩
  obtain ⟨a, b, hab⟩ := two_squares (-N / D)
  let u := N + D * a ^ 2
  have hb : u + D * b ^ 2 = 0 := by
    change N + D * a ^ 2 + D * b ^ 2 = 0
    rw [add_assoc, ← mul_add, hab, mul_div_cancel₀ _ hD, add_neg_cancel]
  have hu : u ≠ 0 := fun e => h ⟨a, e⟩
  have hun : u ≠ N := by
    intro e
    rw [e] at hb
    exact h ⟨b, hb⟩
  refine ⟨(Equiv.swap N u).trans (Equiv.swap 0 N), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hN) (Ne.symm hu),
        Equiv.swap_apply_left]
  intro x hx
  by_cases e : x = N
  · subst x
    refine ⟨a, ?_⟩
    rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu hun]
  by_cases f : x = u
  · subst x
    refine ⟨b, ?_⟩
    rw [Equiv.trans_apply, Equiv.swap_apply_right, Equiv.swap_apply_right, hb]
  refine ⟨0, ?_⟩
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne e f,
      Equiv.swap_apply_of_ne_of_ne hx e]
  simp

/-- Allowed nonzero classes. If the coefficient vanishes we also exclude N. -/
def allowed (N D x : K) : Prop := x ≠ 0 ∧ (D = 0 → x ≠ N)

/-- A local permutation, including characteristic two and the case D = 0. -/
theorem local_permutation (N D : K) :
    ∃ (σ : Equiv.Perm K) (t : K → K),
      (∀ x, allowed N D (σ x) ↔ allowed N D x) ∧
      ∀ x, allowed N D x → x + σ x + D * (t x) ^ 2 = N := by
  classical
  by_cases hD : D = 0
  · subst D
    refine ⟨Equiv.subLeft N, fun _ => 0, ?_, ?_⟩
    · intro x
      change allowed N 0 (N - x) ↔ allowed N 0 x
      simp [allowed, sub_eq_zero, ne_comm, and_comm]
    · intro x _
      change x + (N - x) + 0 * (0 : K) ^ 2 = N
      ring
  obtain ⟨π, h0, hπ⟩ := perm_displacement N D hD
  let σ := π.trans (Equiv.subLeft N)
  have zero : σ 0 = 0 := by
    change N - π 0 = 0
    rw [h0, sub_self]
  have step (x : K) : ∃ t : K, x ≠ 0 → π x = x + D * t ^ 2 := by
    by_cases hx : x = 0
    · exact ⟨0, fun e => (e hx).elim⟩
    obtain ⟨t, ht⟩ := hπ x hx
    exact ⟨t, fun _ => ht⟩
  refine ⟨σ, fun x => Classical.choose (step x), ?_, ?_⟩
  · intro x
    have he : σ x = 0 ↔ x = 0 :=
      ⟨fun hx => σ.injective (hx.trans zero.symm), fun hx => hx ▸ zero⟩
    simp [allowed, hD, he]
  · intro x hx
    change x + (N - π x) + D * (Classical.choose (step x)) ^ 2 = N
    calc
      _ = N - π x + (x + D * (Classical.choose (step x)) ^ 2) := by ring
      _ = N := by rw [← Classical.choose_spec (step x) hx.1, sub_add_cancel]


/-- Coordinatewise assembly on a product of finite fields.
    For a squarefree wheel this is the product side of the Chinese remainder theorem. -/
theorem product_permutation {ι : Type*} {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (N D : ∀ i, F i) :
    ∃ (σ : Equiv.Perm (∀ i, F i)) (t : (∀ i, F i) → ∀ i, F i),
      (∀ x i, allowed (N i) (D i) (σ x i) ↔ allowed (N i) (D i) (x i)) ∧
      ∀ x, (∀ i, allowed (N i) (D i) (x i)) →
        ∀ i, x i + σ x i + D i * (t x i) ^ 2 = N i := by
  classical
  have h (i : ι) := local_permutation (N i) (D i)
  let s := fun i => Classical.choose (h i)
  let u := fun i => Classical.choose (Classical.choose_spec (h i))
  let σ : Equiv.Perm (∀ i, F i) :=
    { toFun := fun x i => s i (x i)
      invFun := fun y i => (s i).symm (y i)
      left_inv := fun x => funext fun i => (s i).symm_apply_apply (x i)
      right_inv := fun y => funext fun i => (s i).apply_symm_apply (y i) }
  refine ⟨σ, fun x i => u i (x i), ?_, ?_⟩
  · exact fun x i => (Classical.choose_spec (Classical.choose_spec (h i))).1 (x i)
  · exact fun x hx i => (Classical.choose_spec (Classical.choose_spec (h i))).2 (x i) (hx i)

#print axioms two_squares
#print axioms perm_displacement
#print axioms local_permutation
#print axioms product_permutation

end SquareShift

