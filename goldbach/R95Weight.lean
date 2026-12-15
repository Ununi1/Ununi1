import Mathlib

/- GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
Finite algebra in the moving-frequency argument for seafire's two-sided shifts.
The asymptotic estimates are outside these finite checks. -/

namespace Moving95
open Finset

/-- Positive weight on a squarefree step restricts its number of prime factors.
The numbers t measure factor sizes on a logarithmic scale. -/
theorem seven {α : Type*} (P : Finset α) (t : α → ℝ)
    (size : ∑ i ∈ P, t i ≤ 1)
    (pos : 0 < 13/8 - ∑ i ∈ P, max 0 (1 - t i / (4/25))) : P.card ≤ 7 := by
  have hm : ∑ i ∈ P, (1 - t i / (4/25)) ≤ ∑ i ∈ P, max 0 (1 - t i / (4/25)) :=
    sum_le_sum fun i _ => le_max_right _ _
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div] at hm
  by_contra! hc
  have hn : (8 : ℝ) ≤ P.card := by exact_mod_cast (show 8 ≤ P.card by omega)
  simp only [div_div_eq_mul_div] at pos hm
  linarith

theorem margin : Real.log 3 < 13/8 * Real.log 2 := by
  have h := Real.log_lt_log (show (0:ℝ) < 3^8 by norm_num)
    (show (3:ℝ)^8 < 2^13 by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith

theorem cost (t : ℝ) (lo : (27/500) ≤ t) (hi : t ≤ (4/25)) :
    (81/500) * (1 - t / (4/25)) / (t * ((81/500) - t)) ≤ 1 / t := by
  have ht : 0 < t := by linarith
  have hg : 0 < (81/500) - t := by linarith
  apply (div_le_div_iff₀ (mul_pos ht hg) ht).mpr
  rw [div_div_eq_mul_div]
  nlinarith [sq_nonneg t]

theorem scales :
    ((81/500) : ℚ) / (27/500) = 3 ∧ ((4/25) : ℚ) / (27/500) < 3 ∧
    (1/6 - (81/500) : ℚ) * 3/11 > 0.00122 ∧
    (2 + (81/500) + 0.001 - 0.21 : ℚ) < 1.99878 ∧
    (1.99878 - 0.9989 : ℚ) = 0.99988 ∧
    (1 - (81/500) : ℚ) > 2/3 ∧ (0.9989 : ℚ) < 0.999 := by norm_num

theorem expand (r s a b c x y z : ℤ)
    (eq : (r+a)*(s+x) + r*s = (r+b)*(s+y) + (r+c)*(s+z)) :
    r*(x-y-z) + s*(a-b-c) = -a*x + b*y + c*z ∧
    (a-c)*x - (b-c)*y = -(r+c)*(x-y-z) - s*(a-b-c) := by
  constructor <;> linear_combination eq

theorem equalDiff (r s a x y z : ℤ)
    (eq : (r+a)*(s+x) + r*s = (r+a)*(s+y) + (r+a)*(s+z)) :
    (r+a)*(x-y-z) = s*a := by linear_combination eq

theorem center (x x' y q q' : ℤ) (h : x+y = 2*q) (h' : x'+y = 2*q') :
    x' - x = 2 * (q'-q) ∧ 2 * (q-x) = y-x := by omega

#print axioms seven
#print axioms margin
#print axioms cost
#print axioms scales
#print axioms expand
#print axioms equalDiff
#print axioms center

end Moving95
