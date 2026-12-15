import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- R92. GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
Finite inequalities for simultaneous shifts in two variables.
No analytic distribution theorem or sheaf estimate is proved here. -/

noncomputable section
namespace R92Mixed
set_option maxHeartbeats 1200000

def cap (t : ℝ) := min ((153/32+t)/9) (3*(1-t)/4)

theorem splitCap (t : ℝ) :
    cap t = if t ≤ 63/248 then (153/32+t)/9 else 3*(1-t)/4 := by
  rw [cap]
  split
  · exact min_eq_left (by linarith)
  · exact min_eq_right (by linarith)

theorem budget {t T : ℝ} (hl : 6/25 ≤ t) (hu : t ≤ 67/250)
    (hT : 109/200 < T) (h : T < cap t) :
    let R := T-t
    let v := 2*T-1
    let b := (2-7/32-2*T)/3
    let y := (1-t)/4
    0 < v ∧ v+R/3 < b ∧ b < R ∧ (39/16)*T+(17/8)*b < 2 ∧
    T-b+v < 1/2 ∧ y < R-v ∧ 2*t < T ∧ 1/6 < R ∧ R < 3*(1/6) ∧
    T/3 < R ∧ T/3 < y ∧ 91/200-T/3 > t ∧ 91/200+2*t < 1 ∧
    2*y < 1-T ∧ 3*t < 1 ∧ 3*y+(1-T) > 1 ∧ y+2*(1-T) > 1 ∧ t < 2*y ∧
    1-T < 3*y ∧ 6*y > 1 ∧ 2/5 < 1-T ∧ (3/2)*T < 1 ∧ t+4*T/3 < 1 := by
  rw [cap, lt_min_iff] at h
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith [h.1,h.2]

theorem five {x y z r s : ℝ} (h : x+y+z+r+s ≤ 1)
    (hx : x ≤ y) (hy : y ≤ z) (hz : z ≤ r) (hr : r ≤ s) :
    x+y ≤ 2/5 := by linarith

theorem diffBudget {T t x y m q : ℝ} (h : t+4*T/3 < 1)
    (hx : x ≤ t) (hy : y ≤ t) (hm : m ≤ T/3) (hq : q ≤ 2*T/3) :
    T + (x+y+2*m)/2 < 1 ∧ T + (x+y+q)/2 < 1 := by
  constructor <;> linarith

theorem combine {a x y : ℝ} (hx : x ≤ a) (hy : y ≤ a) :
    a*(x+y-a) ≤ x*y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem four {a x y z w : ℝ} (h : x+y+z+w = 1)
    (hx : x ≤ a) (hy : y ≤ a) (hz : z ≤ a) (hw : w ≤ a) (ha : 3*a ≤ 1) :
    a^3*(1-3*a) ≤ x*y*z*w := by
  have h₀ : 0 ≤ a := by linarith
  have h₁ : a*(x+y-a) ≤ x*y := combine hx hy
  have h₂ : a*(z+w-a) ≤ z*w := combine hz hw
  have h₃ := combine (a := a) (x := x+y-a) (y := z+w-a) (by linarith) (by linarith)
  calc
    a^3*(1-3*a) = (a*a)*(a*((x+y-a)+(z+w-a)-a)) := by
      rw [← h]
      ring
    _ ≤ (a*a)*((x+y-a)*(z+w-a)) := mul_le_mul_of_nonneg_left h₃ (mul_self_nonneg a)
    _ = (a*(x+y-a))*(a*(z+w-a)) := by ring
    _ ≤ (x*y)*(z*w) :=
      mul_le_mul h₁ h₂ (mul_nonneg h₀ (by linarith)) (mul_nonneg (by linarith) (by linarith))
    _ = x*y*z*w := by ring

theorem productBound {t : ℝ} (hl : 1/4 ≤ t) (hu : t ≤ 67/250) :
    (0.0037:ℝ) < t^3*(1-3*t) := by
  have ht : 0 ≤ t := by linarith
  have ht₂ : t^2 ≤ (67/250:ℝ)^2 := by nlinarith
  have ht₃ : (1/4:ℝ)^3 ≤ t^3 := by
    nlinarith [mul_nonneg (show 0 ≤ t-1/4 by linarith)
      (show 0 ≤ t^2+t/4+1/16 by nlinarith)]
  have hp : 0 ≤ (3*(67/250)-1)*((67/250)^2+(67/250)*t+t^2)+3*t^3 := by
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) hp]

theorem secondBound {t : ℝ} (hl : 1/4 ≤ t) (hu : t ≤ 67/250) :
    (0.075:ℝ) < t*(cap t-t) := by
  rw [splitCap]
  split
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ 153/32-8*(t+1/4) by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 7*(t+67/250)/4-3/4 by linarith)]

theorem cutoff :
    (0.18029369:ℝ) < 0.98744731519 - 0.505833 - 3.389423 * 0.08890027117 := by
  norm_num

theorem expPoly {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (h : x < 1 + y + y^2/2 + y^3/6 + y^4/24 + y^5/120) :
    Real.log x < y := by
  rw [Real.log_lt_iff_lt_exp hx]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg hy 6)
  convert h using 1
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem tail :
    5/18 < (0.2785:ℝ) ∧
    (0.00106:ℝ) < 0.18029369 - 3.389423 *
      Real.log ((0.2785*(1-0.268))/(0.268*(1-0.2785))) := by
  have h : Real.log ((0.2785*(1-0.268))/(0.268*(1-0.2785))) <
      0.1792301 / 3.389423 := by
    apply expPoly <;> norm_num
  refine ⟨by norm_num,?_⟩
  linarith

theorem remainder :
    (-1.682621:ℝ) < 0.6507131 - 7/3 := by norm_num

#print axioms splitCap
#print axioms budget
#print axioms five
#print axioms diffBudget
#print axioms combine
#print axioms four
#print axioms productBound
#print axioms secondBound
#print axioms cutoff
#print axioms expPoly
#print axioms tail
#print axioms remainder

end R92Mixed
end
