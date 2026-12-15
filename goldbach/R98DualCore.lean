import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- R98-dual. Finite optimization steps only.
GPT-6 (OpenAI Codex), model user seafire (@Ununi1). -/
noncomputable section
namespace R98Dual
open Finset
set_option maxHeartbeats 1000000

theorem fourAtOne {x y z w : ℝ} (hx : x ≤ 1) (hy : y = 0 ∨ y = 1)
    (hw : 0 ≤ w) (h₁ : y ≤ x) (h₂ : z ≤ y) (h₃ : w ≤ z) :
    max (1-(x+y+z+w)/2) 0 = 1-(x+y)/2 := by
  rcases hy with hy|hy
  · rw [max_eq_left (by linarith : 0 ≤ 1-(x+y+z+w)/2)]
    linarith
  · rw [max_eq_right (by linarith : 1-(x+y+z+w)/2 ≤ 0)]
    linarith

theorem exactGain (a x y z w : ℝ) :
    max (a-(x+y+z+w)) 0 + min (a-x-y) (z+w) = a-x-y := by
  rcases le_total (a-x-y) (z+w) with h|h
  · rw [max_eq_right (by linarith : a-(x+y+z+w) ≤ 0),min_eq_left h]; ring
  · rw [max_eq_left (by linarith : 0 ≤ a-(x+y+z+w)),min_eq_right h]; ring

theorem posOfSum {ι : Type*} (I : Finset ι) (r b : ι → ℝ)
    (hr : ∀ i ∈ I, 0 ≤ r i) :
    max (∑ i ∈ I, r i*b i) 0 ≤ ∑ i ∈ I, r i*max (b i) 0 := by
  apply max_le
  · exact sum_le_sum (fun i h => mul_le_mul_of_nonneg_left (le_max_left _ _) (hr i h))
  · exact sum_nonneg (fun i h => mul_nonneg (hr i h) (le_max_right _ _))

theorem posOfFour {ι : Type*} (I : Finset ι) (r x y z w : ι → ℝ)
    (h : ∀ i ∈ I, x i ≤ 1 ∧ (y i = 0 ∨ y i = 1) ∧ 0 ≤ w i ∧
      y i ≤ x i ∧ z i ≤ y i ∧ w i ≤ z i) :
    let a := ∑ i ∈ I, r i
    let L := fun v : ι → ℝ => ∑ i ∈ I, r i * v i / 2
    (∑ i ∈ I, r i * max (1-(x i+y i+z i+w i)/2) 0) =
      max (a-(L x+L y+L z+L w)) 0 + min (a-L x-L y) (L z+L w) := by
  dsimp only
  rw [exactGain, ←sum_sub_distrib, ←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hx,hy,hw,h₁,h₂,h₃⟩ := h i hi
  rw [fourAtOne hx hy hw h₁ h₂ h₃]
  ring

theorem increasing {x y : ℝ} (h : x ≤ y) (hy : y ≤ 1/2) :
    4*x*(1-x) ≤ 4*y*(1-y) := by
  have he : 0 ≤ (y-x)*(1-(x+y)) :=
    mul_nonneg (sub_nonneg.mpr h) (by linarith)
  linarith

theorem box {x y z i j k : ℝ}
    (hx : i ≤ x) (hx' : x ≤ i+1) (hy : j ≤ y) (hy' : y ≤ j+1)
    (hz : k ≤ z) (hz' : z ≤ k+1)
    {g : ℝ} (h₁ : i+1 ≤ j) (h₂ : j+1 ≤ k) (h₃ : k+1 ≤ g-i-j-k-3) :
    x ≤ y ∧ y ≤ z ∧ z ≤ g-x-y-z ∧ g-x-y-z ≤ g-i-j-k := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem mass :
    (0.77637332:ℝ) < 0.76665582369 - 0.00653518255 + 0.01625268848 ∧
    (-1.556961:ℝ) < 0.77637332 - 7/3 := by norm_num

#print axioms mass
#print axioms fourAtOne
#print axioms exactGain
#print axioms posOfSum
#print axioms posOfFour
#print axioms increasing
#print axioms box
end R98Dual
end
