import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
Finite reflection identities for a set of deleted primes and a compensating set.
The residue discrepancy is a hypothesis. No asymptotic estimate is asserted.

Model: GPT-6 (OpenAI Codex). Model user: seafire (@Ununi1).
-/
namespace ReflectionSieve

open Finset

def active (D : Finset ℕ) (M : ℕ) : Finset ℕ :=
  D.filter fun p => (M - p).Prime

def original (M : ℕ) : Finset ℕ :=
  (range M).filter fun p => p.Prime ∧ (M - p).Prime

def survives (D : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (original M).filter fun p => p ∉ D ∧ M - p ∉ D

theorem loss_bound (D : Finset ℕ) (M : ℕ) :
    (original M).card ≤ (survives D M).card + 2 * (active D M).card := by
  let T := active D M
  have hs : original M ⊆ survives D M ∪ (T ∪ T.image (M - ·)) := by
    intro p hp
    obtain ⟨hpM, hp', hq⟩ := mem_filter.mp hp
    have hsub := Nat.sub_sub_self (mem_range.mp hpM).le
    by_cases hd : p ∈ D
    · exact mem_union.mpr <| Or.inr <| mem_union.mpr <| Or.inl <| mem_filter.mpr ⟨hd,hq⟩
    by_cases he : M - p ∈ D
    · refine mem_union.mpr <| Or.inr <| mem_union.mpr <| Or.inr <| mem_image.mpr ?_
      exact ⟨M-p, mem_filter.mpr ⟨he, hsub.symm ▸ hp'⟩, hsub⟩
    exact mem_union.mpr <| Or.inl <| mem_filter.mpr ⟨hp, hd, he⟩
  have h : (T ∪ T.image (M - ·)).card ≤ T.card + T.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  rw [two_mul]
  exact ((card_le_card hs).trans (card_union_le _ _)).trans (Nat.add_le_add_left h _)

theorem no_sum (D A : Finset ℕ) (M : ℕ)
    (h : let S := ((Ioo 1 M).filter Nat.Prime \ D) ∪ A
         ∀ x ∈ S, ∀ y ∈ S, x + y ≠ M) :
    (original M).card ≤ 2 * (active D M).card := by
  have he : survives D M = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hp', hd, he⟩ := mem_filter.mp hp
    obtain ⟨hpM, hp₁, hp₂⟩ := mem_filter.mp hp'
    have hpM' := mem_range.mp hpM
    have hqM' : M - p < M := Nat.sub_lt (Nat.zero_lt_of_lt hpM') hp₁.pos
    exact h p (mem_union.mpr <| Or.inl <| mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp₁.one_lt, hpM'⟩, hp₁⟩, hd⟩)
      (M-p) (mem_union.mpr <| Or.inl <| mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp₂.one_lt, hqM'⟩, hp₂⟩, he⟩)
      (Nat.add_sub_of_le hpM'.le)
  simpa only [he, card_empty, zero_add] using loss_bound D M


/-- Small factors detected by the size and unit-residue conditions. -/
theorem principal_bound (A D P : Finset ℕ) (E : ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hd : ∀ d ∈ D, d.Prime)
    (hc : A.card ≤ D.card + E)
    (hu : ∀ p ∈ P, (D.filter fun d => ¬ p ∣ d).card ≤
          (A.filter fun a => ¬ p ∣ a).card + E) :
    (P.biUnion (fun p => A.filter fun a => p ∣ a)).card ≤ P.card * (1 + 2 * E) := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _p ∈ P, (1 + 2 * E) := by
      refine sum_le_sum fun p h => ?_
      have hdp : D.filter (fun d => p ∣ d) ⊆ {p} := by
        intro d h'
        obtain ⟨hd',hdiv⟩ := mem_filter.mp h'
        have he := ((Nat.dvd_prime (hd d hd')).mp hdiv).resolve_left (hp p h).ne_one
        exact mem_singleton.mpr he.symm
      have h1 := (card_le_card hdp).trans_eq (card_singleton p)
      have h2 := card_filter_add_card_filter_not (s := D) (fun d => p ∣ d)
      have h3 := card_filter_add_card_filter_not (s := A) (fun a => p ∣ a)
      have h4 := hu p h
      omega
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]

def ap (X : Finset ℕ) (M d : ℕ) := (X.filter fun x => x ≡ M [MOD d]).card

section Sieve
variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

def weight (R : Finset ℕ) (w : ℕ → K) (M x : ℕ) :=
  ∑ d ∈ R, if x ≡ M [MOD d] then w d else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem square_expand (R : Finset ℕ) (w : ℕ → K) (X : Finset ℕ) (M : ℕ) :
    (∑ x ∈ X, weight R w M x ^ 2) =
    ∑ d ∈ R, ∑ e ∈ R, (w d * w e) * (ap X M (d.lcm e) : K) := by
  simp only [weight, sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  unfold ap
  rw [← sum_boole, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [← Nat.modEq_and_modEq_iff_modEq_lcm]
  by_cases hd : x ≡ M [MOD d] <;> by_cases he : x ≡ M [MOD e] <;> simp [hd,he,mul_comm]

theorem square_transfer (R : Finset ℕ) (w : ℕ → K) (D A : Finset ℕ) (M : ℕ) (E : K)
    (hw : ∀ d ∈ R, |w d| ≤ 1)
    (hE : ∀ d ∈ R, ∀ e ∈ R, |(ap D M (d.lcm e) : K) - ap A M (d.lcm e)| ≤ E) :
    (∑ x ∈ D, weight R w M x ^ 2) ≤
    (∑ x ∈ A, weight R w M x ^ 2) + (R.card : K) ^ 2 * E := by
  rw [← sub_le_iff_le_add', square_expand, square_expand, ← sum_sub_distrib]
  have h : (∑ _d ∈ R, ∑ _e ∈ R, E) = (R.card : K) ^ 2 * E := by
    simp only [sum_const, nsmul_eq_mul, sq, mul_assoc]
  rw [← h]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun e he => ?_
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  have hw' : |w d| * |w e| ≤ 1 :=
    (mul_le_mul (hw d hd) (hw e he) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact (mul_le_of_le_one_left (abs_nonneg _) hw').trans (hE d hd e he)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem prime_weight (R : Finset ℕ) (w : ℕ → K) (M x z : ℕ)
    (hR : 1 ∈ R) (hw : w 1 = 1) (hb : ∀ d ∈ R, d ≤ z)
    (hp : (M-x).Prime) (hz : z < M-x) : weight R w M x = 1 := by
  unfold weight
  rw [sum_eq_single_of_mem 1 hR, ite_eq_left Nat.modEq_one, hw]
  intro d hd hn
  refine ite_eq_right fun he => ?_
  have hdvd := (Nat.modEq_iff_dvd' (by omega : x ≤ M)).mp he
  have hde := (Nat.dvd_prime hp).mp hdvd
  have := hb d hd
  omega

theorem reflection_transfer (R : Finset ℕ) (w : ℕ → K) (D A : Finset ℕ) (M z : ℕ) (E : K)
    (hR : 1 ∈ R) (h1 : w 1 = 1) (hb : ∀ d ∈ R, d ≤ z)
    (hw : ∀ d ∈ R, |w d| ≤ 1)
    (hE : ∀ d ∈ R, ∀ e ∈ R, |(ap D M (d.lcm e) : K) - ap A M (d.lcm e)| ≤ E) :
    ((active D M).card : K) ≤ (z : K) +
      ((∑ x ∈ A, weight R w M x ^ 2) + (R.card : K)^2 * E) := by
  let T := active D M
  let S := T.filter fun x => M - x ≤ z
  let B := T.filter fun x => ¬ M - x ≤ z
  have hS : S.card ≤ z := by
    have hs : S ⊆ (range z).image (fun j => M - (j + 1)) := by
      intro x hx
      obtain ⟨ht, he⟩ := mem_filter.mp hx
      have hp := (mem_filter.mp ht).2.pos
      exact mem_image.mpr ⟨M-x-1, mem_range.mpr (by omega), by omega⟩
    exact ((card_le_card hs).trans card_image_le).trans_eq (card_range _)
  have hB : (B.card : K) ≤ ∑ x ∈ D, weight R w M x ^ 2 := by
    have he : (B.card : K) = ∑ x ∈ B, weight R w M x ^ 2 := by
      calc
        (B.card : K) = ∑ _x ∈ B, (1 : K) := by simp
        _ = _ := by
          refine sum_congr rfl fun x hx => ?_
          obtain ⟨ht,hz⟩ := mem_filter.mp hx
          have hp := (mem_filter.mp ht).2
          rw [prime_weight R w M x z hR h1 hb hp (lt_of_not_ge hz), one_pow]
    rw [he]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => sq_nonneg _
    exact fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1
  have ht : S.card + B.card = T.card := card_filter_add_card_filter_not (fun x => M-x ≤ z)
  change (T.card : K) ≤ _
  rw [← ht, Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr hS) (hB.trans (square_transfer R w D A M E hw hE))

end Sieve

section Projection

variable {ι Ω K : Type*} [DecidableEq ι] [CommRing K]

/-- Repeating the same zero-one coordinate does not change a monomial. -/
theorem binary_product (S T : Finset ι) (X : ι → K)
    (hx : ∀ i, X i = 0 ∨ X i = 1) :
    (∏ i ∈ S, X i) * (∏ i ∈ T, X i) = ∏ i ∈ S ∪ T, X i := by
  rw [← prod_union_inter]
  by_cases hu : ∀ i ∈ S ∩ T, X i = 1
  · rw [prod_eq_one hu, mul_one]
  push Not at hu
  obtain ⟨i, h, hi⟩ := hu
  have hm : i ∈ S ∪ T := mem_union.mpr (Or.inl (mem_inter.mp h).1)
  rw [prod_eq_zero hm ((hx i).resolve_right hi), zero_mul]

/-- The expected product with a contrast equals zero unless its support is present.
The moment identities encode independence of the binary coordinates. -/
theorem monomial_projection (W : Finset Ω) (mass : Ω → K) (X : Ω → ι → K)
    (p a b : ι → K) (hx : ∀ t i, X t i = 0 ∨ X t i = 1)
    (hmean : ∀ S : Finset ι, (∑ t ∈ W, mass t * (∏ i ∈ S, X t i)) = ∏ i ∈ S, p i)
    (hzero : ∀ i, a i * p i + b i = 0) (hone : ∀ i, a i + b i = 1)
    (S D : Finset ι) :
    (∑ t ∈ W, mass t * (∏ i ∈ S, X t i) * (∏ i ∈ D, (a i * X t i + b i))) =
      if D ⊆ S then ∏ i ∈ S, p i else 0 := by
  induction D using Finset.induction_on generalizing S with
  | empty => simp [hmean]
  | @insert i D hi ih =>
    have hu (t : Ω) : X t i * (∏ j ∈ S, X t j) = ∏ j ∈ insert i S, X t j := by
      simpa only [prod_singleton, singleton_union] using
        (binary_product {i} S (X t) (hx t))
    have hsub : D ⊆ insert i S ↔ D ⊆ S := by
      refine ⟨fun h j hj => ?_, fun h j hj => mem_insert_of_mem (h hj)⟩
      exact (mem_insert.mp (h hj)).resolve_left (fun he => hi (he ▸ hj))
    have hsplit (t : Ω) :
        mass t * (∏ j ∈ S, X t j) * (∏ j ∈ insert i D, (a j * X t j + b j)) =
        a i * (mass t * (∏ j ∈ insert i S, X t j) * (∏ j ∈ D, (a j * X t j + b j))) +
        b i * (mass t * (∏ j ∈ S, X t j) * (∏ j ∈ D, (a j * X t j + b j))) := by
      rw [prod_insert hi, ← hu t]
      ring
    simp only [hsplit, sum_add_distrib, ← mul_sum, ih, hsub, insert_subset_iff]
    by_cases ht : D ⊆ S
    · by_cases hm : i ∈ S
      · simp only [ht, hm, and_self, ite_true, insert_eq_of_mem hm]
        rw [← add_mul, hone i, one_mul]
      · simp only [ht, hm, false_and, ite_true, ite_false, prod_insert hm]
        rw [← mul_assoc, ← add_mul, hzero i, zero_mul]
    · simp [ht]

/-- Projection of the whole square onto a fixed support.
With p(i) = 1/(i-1) this yields the folded coefficient indexed by a conductor. -/
theorem square_projection (W : Finset Ω) (mass : Ω → K) (X : Ω → ι → K)
    (p a b : ι → K) (hx : ∀ t i, X t i = 0 ∨ X t i = 1)
    (hmean : ∀ S : Finset ι, (∑ t ∈ W, mass t * (∏ i ∈ S, X t i)) = ∏ i ∈ S, p i)
    (hzero : ∀ i, a i * p i + b i = 0) (hone : ∀ i, a i + b i = 1)
    (R : Finset (Finset ι)) (w : Finset ι → K) (D : Finset ι) :
    (∑ t ∈ W, mass t * (∑ S ∈ R, w S * (∏ i ∈ S, X t i)) ^ 2 *
      (∏ i ∈ D, (a i * X t i + b i))) =
    ∑ S ∈ R, ∑ T ∈ R, w S * w T * (if D ⊆ S ∪ T then ∏ i ∈ S ∪ T, p i else 0) := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← monomial_projection W mass X p a b hx hmean hzero hone, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← binary_product S T (X t) (hx t)]
  ring

end Projection


#print axioms loss_bound
#print axioms no_sum
#print axioms principal_bound
#print axioms square_expand
#print axioms square_transfer
#print axioms prime_weight
#print axioms reflection_transfer

#print axioms binary_product
#print axioms monomial_projection
#print axioms square_projection

end ReflectionSieve
