/-
Model: GPT-6 (OpenAI Codex)
Model user: seafire (GitHub @Ununi1)

Two-sided concentration on bipartite graphs.
The proof uses only edge degrees. No primality test or estimate of
the density of primes enters the finite inequality.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Band
open scoped Classical

private theorem mono {S : Finset ℕ} {f g : ℕ → ℚ}
    (h : ∀ x ∈ S, f x ≤ g x) :
    ∑ x ∈ S, f x ≤ ∑ x ∈ S, g x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact add_le_add (h x (Finset.mem_insert_self _ _))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

private theorem swap (S T : Finset ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ x ∈ S, ∑ y ∈ T, f x y = ∑ y ∈ T, ∑ x ∈ S, f x y := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    simp only [Finset.sum_insert hx, Finset.sum_add_distrib, ih]

noncomputable def deg (P : Finset ℕ) (E : ℕ → ℕ → Prop) (x : ℕ) : ℚ :=
  ((P.filter (E x)).card : ℚ)

private theorem pos {P : Finset ℕ} {E : ℕ → ℕ → Prop} {x y : ℕ}
    (hy : y ∈ P) (he : E x y) : 0 < deg P E x :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy,he⟩⟩)

private theorem cap {P : Finset ℕ} {E F : ℕ → ℕ → Prop}
    {x y : ℕ} (hx : x ∈ P) (hy : y ∈ P) (he : E x y)
    (h : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, E a b → E c b → F a c) :
    deg P (fun i j => E j i) y ≤ deg P F x := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hz,hez⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hz,h x hx y hy z hz he hez⟩

noncomputable def charge (P : Finset ℕ) (E : ℕ → ℕ → Prop) (x y : ℕ) : ℚ :=
  if E x y then deg P (fun i j => E j i) y / deg P E x else 0

private theorem row {P : Finset ℕ} {E F : ℕ → ℕ → Prop}
    (h : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, E a b → E c b → F a c)
    (x : ℕ) (hx : x ∈ P) :
    ∑ y ∈ P, charge P E x y ≤ deg P F x := by
  unfold charge
  rw [← Finset.sum_filter]
  by_cases e : (P.filter (E x)).Nonempty
  · have hx' : 0 < deg P E x := Nat.cast_pos.mpr (Finset.card_pos.mpr e)
    calc
      _ ≤ ∑ _y ∈ P.filter (E x), deg P F x / deg P E x := by
        apply mono
        intro y hy
        obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
        exact div_le_div_of_nonneg_right (cap hx hy he h) hx'.le
      _ = deg P F x := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_div_cancel₀ _ hx'.ne'
  · rw [Finset.not_nonempty_iff_eq_empty.mp e, Finset.sum_empty]
    exact Nat.cast_nonneg _

private theorem both {P : Finset ℕ} {E : ℕ → ℕ → Prop}
    {x y : ℕ} (hx : x ∈ P) (hy : y ∈ P) :
    (if E x y then (2:ℚ) else 0) ≤
      charge P E x y + charge P (fun i j => E j i) y x := by
  by_cases he : E x y
  · have ha := pos hy he
    have hb := pos (E:=fun i j => E j i) (x:=y) hx he
    simp only [charge, he, ↓reduceIte]
    field_simp
    nlinarith [sq_nonneg (deg P E x - deg P (fun i j => E j i) y)]
  · simp [charge, he]

/-- If every two edges with a common right endpoint have F-related
left endpoints, and symmetrically on the other side, the number of
edges is bounded by the number of ordered F-related pairs. -/
theorem concentration {P : Finset ℕ} {E F : ℕ → ℕ → Prop}
    (hl : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, E a b → E c b → F a c)
    (hr : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, E b a → E b c → F a c) :
    ∑ x ∈ P, deg P E x ≤ ∑ x ∈ P, deg P F x := by
  have h :
      (∑ x ∈ P, (deg P E x + deg P E x)) ≤
        ∑ x ∈ P, ∑ y ∈ P, (charge P E x y + charge P (fun i j => E j i) y x) := by
    apply mono
    intro x hx
    have t : deg P E x + deg P E x = ∑ y ∈ P, if E x y then (2:ℚ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      unfold deg
      linarith
    rw [t]
    exact mono fun _ hy => both hx hy
  simp only [Finset.sum_add_distrib] at h
  rw [swap P P (fun x y => charge P (fun i j => E j i) y x)] at h
  have h1 := mono (row hl)
  have h2 := mono (row (E:=fun i j => E j i) hr)
  linarith

section Paths

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Any two arguments whose images are within 2B are within H. -/
def separated (f : ℕ → K) (B H : K) : Prop :=
  ∀ m n : ℕ, f m ≤ f n + 2*B → f n ≤ f m + 2*B → (m : K) ≤ n+H

def hit (f : ℕ → K) (B : K) (x y : ℕ) : Prop :=
  (x : K) ≤ f (x+y) + B ∧ f (x+y) ≤ (x : K) + B

def near (H : K) (a c : ℕ) : Prop :=
  (a : K) ≤ c+H ∧ (c : K) ≤ a+H

private theorem localize {f : ℕ → K} {B H : K} (h : separated f B H)
    {a b c : ℕ} (ha : hit f B b a) (hc : hit f B b c) : near H a c := by
  have h1 : f (b+a) ≤ f (b+c)+2*B := by linarith [ha.2,hc.1]
  have h2 : f (b+c) ≤ f (b+a)+2*B := by linarith [hc.2,ha.1]
  have h3 := h _ _ h1 h2
  have h4 := h _ _ h2 h1
  rw [Nat.cast_add, Nat.cast_add] at h3 h4
  constructor <;> linarith

private theorem mirror {f : ℕ → K} {B : K} {a b : ℕ}
    (h : hit f B a b) : hit (fun n => (n:K)-f n) B b a := by
  simp only [hit, Nat.add_comm b a, Nat.cast_add]
  constructor <;> linarith [h.1,h.2]

theorem path_bound {f : ℕ → K} {B H : K}
    (P : Finset ℕ) (h : separated f B H)
    (g : separated (fun n => (n:K)-f n) B H) :
    ∑ x ∈ P, deg P (hit f B) x ≤ ∑ x ∈ P, deg P (near H) x := by
  exact concentration
    (fun _ _ _ _ _ _ ha hc => localize g (mirror ha) (mirror hc))
    (fun _ _ _ _ _ _ ha hc => localize h ha hc)

end Paths
end Band
#print axioms Band.path_bound
#print axioms Band.concentration
