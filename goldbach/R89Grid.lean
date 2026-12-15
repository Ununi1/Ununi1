import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- R89. Finite estimates and arithmetic separation in seafire's bidirectional shifts.
GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
The analytic sieve and the result on three-term progressions are separate inputs. -/
open Finset
namespace AlignedRows

theorem sharedMoment {ι : Type*} (S : Finset ι) (A : ι → ℝ) :
    (∑ i ∈ S, A i)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, (A i)^2 := by
  have h : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (A i - A j)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul] at h
  nlinarith

theorem sparseLoss (C B n s d : ℝ)
    (h1 : C ^ 2 ≤ d^2 * n * s * B) (h2 : B ≤ n^5 * s^9)
    (hd : 0 ≤ d) (hn : 0 ≤ n) (hs : 0 ≤ s) :
    C ≤ d*n^3*s^5 := by
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2
    (mul_nonneg (mul_nonneg (sq_nonneg d) hn) hs))
  have h4 : C^2 ≤ (d*n^3*s^5)^2 := by
    convert h3 using 1
    ring
  have h5 := mul_nonneg (mul_nonneg hd (pow_nonneg hn 3)) (pow_nonneg hs 5)
  nlinarith

theorem noCoincidence (b g x y i j : ℤ)
    (bg : b ∣ g) (ng : g ≠ 0) (sep : x ≠ y → ¬ b ∣ x - y)
    (h : x + i*g = y + j*g) : x = y ∧ i = j := by
  have hxy : x - y = (j-i)*g := by linarith
  have e : x = y := by
    by_contra hn
    apply sep hn
    rw [hxy]
    exact dvd_mul_of_dvd_right bg _
  refine ⟨e, ?_⟩
  apply mul_right_cancel₀ ng
  linarith

theorem noZero (t d h j : ℤ) (hd : ¬ t ∣ d) (ht : t ∣ h) :
    d + j*h ≠ 0 := by
  intro he
  have e : d = (-j)*h := by linarith
  exact hd (e.symm ▸ dvd_mul_of_dvd_right ht (-j))

end AlignedRows
#print axioms AlignedRows.sharedMoment
#print axioms AlignedRows.sparseLoss
#print axioms AlignedRows.noCoincidence
#print axioms AlignedRows.noZero
