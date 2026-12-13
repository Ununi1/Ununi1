import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite inequalities used in R33 and the conditional argument R35.
No hypothesis on prime distributions is proved here.
Model: GPT-6 (OpenAI Codex). Model user: seafire (@Ununi1).
-/
namespace OverlapChecks

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- There are d available residues and a,b new exclusions with union of size c. -/
theorem local_factor (d a b c P : K) (hd : 2 ≤ d)
    (ha : a ≤ 1) (hb : b ≤ 1) (hb0 : 0 ≤ b) (hc : c ≤ a + b)
    (hP : 0 ≤ P) (hp : P ≤ d * (d - 2)) :
    P * ((d - a) * (d - b)) ≤ (P + 1) * (d * (d - c)) := by
  have hd0 : 0 ≤ d := by linarith
  have ab : a*b ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right ha hb0
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hc hd0
  have h₂ : (d-a)*(d-b) ≤ d*(d-c)+1 := by linarith
  have h₃ : d-2 ≤ d-c := by linarith
  have h₄ := hp.trans (mul_le_mul_of_nonneg_left h₃ hd0)
  have h₅ := mul_le_mul_of_nonneg_left h₂ hP
  linarith only [h₄, h₅]

/-- P=(p-2)(p-4) is an admissible choice when d is at least p-2. -/
theorem denominator (p d : K) (hp : 7 ≤ p) (hd : p-2 ≤ d) :
    0 ≤ (p-2)*(p-4) ∧ (p-2)*(p-4) ≤ d*(d-2) := by
  have h₁ : 0 ≤ p - 2 := by linarith
  have h₂ : 0 ≤ p - 4 := by linarith
  exact ⟨mul_nonneg h₁ h₂, mul_le_mul hd (by linarith) h₂ (by linarith)⟩

/-- 4177/3120 is the rational Taylor majorant in the final paragraph of R35. -/
theorem margin (lhs rhs : K) (hr : 0 < rhs)
    (model : 3120 * 29^2 * lhs ≤ 4177 * 35^2 * rhs) :
    100 * lhs < 196 * rhs := by
  linarith

/-- Control the transfer error and the remaining steps before changing the factor. -/
theorem absorb (lhs rhs a b t : K) (hb : 0 < b)
    (model : 100 * a ≤ 196 * b)
    (left : 1000 * (lhs - a) ≤ 5 * b)
    (right : 1000 * (b - rhs) ≤ 5 * b)
    (tail : 1000 * t ≤ 5 * b) :
    100 * lhs ≤ 198 * rhs ∧ lhs + t ≤ 2 * rhs := by
  constructor <;> linarith

/-- A lower first moment on the retained steps and an upper second moment
on all steps give a bound for the number of retained steps. -/
theorem many_steps {ι : Type*} (s all : Finset ι) (hs : s ⊆ all)
    (z : ι → K) (a b : K) (ha : 0 ≤ a)
    (hl : a ≤ ∑ i ∈ s, z i) (hu : ∑ i ∈ all, z i ^ 2 ≤ b) :
    a ^ 2 ≤ (s.card : K) * b := by
  have hc : (∑ i ∈ s, z i) ^ 2 ≤ (s.card : K) * ∑ i ∈ s, z i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : K)) z
  have hsub : ∑ i ∈ s, z i ^ 2 ≤ ∑ i ∈ all, z i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => sq_nonneg (z i))
  have hh : a^2 ≤ (∑ i ∈ s, z i)^2 := by
    rw [sq, sq]
    exact mul_le_mul hl hl ha (ha.trans hl)
  exact hh.trans (hc.trans (mul_le_mul_of_nonneg_left (hsub.trans hu) (Nat.cast_nonneg _)))

#print axioms local_factor
#print axioms denominator
#print axioms margin
#print axioms absorb
#print axioms many_steps

end OverlapChecks
