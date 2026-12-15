import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

/- Scalar comparisons in the marked model and the loss substitution.
GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
The logarithms and cubature are separately bounded in Python. -/
noncomputable section
namespace R106Extra

theorem ratioSmall {x : ℝ} (hx : 1/6 ≤ x) (hd : x < 3/5) :
    50/13 ≤ 2*(1-x)/(3/5-x) := by
  rw [le_div_iff₀ (by linarith : 0 < 3/5-x)]
  linarith

theorem ratioLarge {x : ℝ} (hx : 1/3 ≤ x) (hd : x < 3/5) :
    5 ≤ 2*(1-x)/(3/5-x) := by
  rw [le_div_iff₀ (by linarith : 0 < 3/5-x)]
  linarith

theorem active {x z : ℝ} (hx : 1/6 ≤ x) (hz : 1/6 ≤ z)
    (h : 2*z < 3/5-x) :
    2*(1-x)/(3/5-x) ≤ 22/5 ∧ (3/5-x)/z-1 ≤ 8/5 ∧
      37/13 ≤ (1-x-z)/z := by
  have hp : 0 < z := by linarith
  have hq : 0 < 3/5-x := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [div_le_iff₀ hq]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]; linarith
  · rw [le_div_iff₀ hp]; linarith

theorem twoMarks {x : ℝ} (hx : 1/3 ≤ x) (hd : x < 3/5) :
    8/(3*(1-x)) ≤ 2/(3/5-x) ∧ 3/5-x < 2*(1/6) := by
  constructor
  · rw [div_le_div_iff₀ (by linarith : 0 < 3*(1-x)) (by linarith : 0 < 3/5-x)]
    linarith
  · linarith

theorem oldSecond {t s : ℝ} (h : 1/6 ≤ t) (hs : (1-t)/14 ≤ s) :
    57/64-3*(t+s)/2 < (1+t)/2 := by linarith

theorem substitution :
    let D : ℝ := (0.5003935-0.4967225)+(3.380115-3.375729)*0.10944465185413
    (0.91705310:ℝ) < (3.66516292749+1.63860462259+0.01914390354301)/2 -
      0.4967225 - 3.375729*0.36960316559 ∧
    1.11700566 < 1.10870362+2*D ∧
    1.02921412 < 1.10870362+2*D - 0.087791541 ∧
    0.78822578 < 0.78444835+0.91*D ∧
    -1.545108 < 0.78444835+0.91*D-7/3 := by
  dsimp only
  norm_num

#print axioms ratioSmall
#print axioms ratioLarge
#print axioms active
#print axioms twoMarks
#print axioms oldSecond
#print axioms substitution
end R106Extra
end
