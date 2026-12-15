import Mathlib

/- GPT-6 (OpenAI Codex) for seafire (@Ununi1), originator of the two-sided shifts.
Finite identities and inequalities only. -/
namespace Offset97
open Finset

theorem phase_identity (s r v u e : ℤ) :
    r*s + (v*(s+e*r)+u) + e*v^2-u = (r+v)*(s+e*v) := by ring

theorem reciprocal_identity (q D u r e : ℚ) (hr : r ≠ 0) :
    (D-u)/(5*(q/r+e*r)) = (D-u)*r/(5*(q+e*r^2)) := by
  rw [show 5*(q+e*r^2) = (5*(q/r+e*r))*r by field_simp]
  exact (mul_div_mul_right _ _ hr).symm

theorem gram_bound {ι : Type} [Fintype ι] (m : ι → ι → ℝ)
    (x : ι → ℝ) (C : ℝ) (nonneg : ∀ i j, 0 ≤ m i j)
    (symm : ∀ i j, m i j = m j i) (rows : ∀ i, ∑ j, m i j ≤ C) :
    ∑ i, ∑ j, m i j * (x i * x j) ≤ C * ∑ i, x i ^ 2 := by
  have aux : ∑ i, ∑ j, m i j * x i ^ 2 ≤ C * ∑ i, x i ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (rows i) (sq_nonneg _)
  have swap : ∑ i, ∑ j, m i j * x j ^ 2 = ∑ i, ∑ j, m i j * x i ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [symm j i]))
  have h : ∑ i, ∑ j, 2 * (m i j * (x i * x j)) ≤
      ∑ i, ∑ j, (m i j * x i ^ 2 + m i j * x j ^ 2) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    nlinarith [mul_nonneg (nonneg i j) (sq_nonneg (x i - x j))]
  simp only [← mul_sum, sum_add_distrib] at h
  linarith

theorem bounds (a η : ℚ)
    (h : (1/5 ≤ a ∧ a ≤ 4385/10000 ∧ η = 1/100) ∨
      (27274/100000 ≤ a ∧ a ≤ 499995/1000000 ∧ η = 1/1000000)) :
    0 < η ∧ 20*η ≤ a ∧ 7*η < a/2 ∧ 10*η ≤ 1-2*a ∧
    1-167/1000 + 165/1000 < (9985/10000 : ℚ) := by
  rcases h with ⟨h,g,f⟩ | ⟨h,g,f⟩ <;> subst η <;> constructor <;>
    first | norm_num; done | repeat' first | constructor | linarith

theorem bad_rows {ι : Type} (s : Finset ι) (loss : ι → ℝ) (b : ℝ)
    (f : ∀ i ∈ s, b ≤ loss i) : s.card * b ≤ ∑ i ∈ s, loss i := by
  simpa using (sum_le_sum f : ∑ _i ∈ s, b ≤ ∑ i ∈ s, loss i)

#print axioms phase_identity
#print axioms reciprocal_identity
#print axioms gram_bound
#print axioms bounds
#print axioms bad_rows
end Offset97
