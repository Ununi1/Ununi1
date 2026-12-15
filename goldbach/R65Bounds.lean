import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Real Set MeasureTheory

/-!
Numerical part of R65. The last theorem checks a real inequality with an interval integral.
No distribution estimate and no representation theorem is assumed or certified here.
Model GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
-/

namespace GoldbachR65
noncomputable section

set_option maxHeartbeats 1000000

lemma first_log : (568555 : ℝ) / 1000000 < log (309 / 175) := by
  have h := Real.sum_range_le_log_div
    (show (0 : ℝ) ≤ 67 / 242 by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma second_log : log (104648 / 51125) < (716331 : ℝ) / 1000000 := by
  have h := Real.log_div_le_sum_range_add
    (show (0 : ℝ) ≤ 53523 / 155773 by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma third_log : log (373 / 254) < (38426 : ℝ) / 100000 := by
  have h := Real.log_div_le_sum_range_add
    (show (0 : ℝ) ≤ 119 / 627 by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h
  linarith

def mainTerm (a m b : ℝ) :=
  4 * log 3 - 4 * log (7*m/(1-m)) -
    (2/b) * log (a*(b-(5/2)*m)/(m*(b-(5/2)*a))) - 1/72

theorem mainTerm_lower :
    (6517 : ℝ)/10000 < mainTerm (127/500) (25/128) (57/64) := by
  have h := first_log
  rw [show (309:ℝ)/175 = 3/(175/103) by norm_num,
      log_div (by norm_num) (by norm_num)] at h
  norm_num [mainTerm]
  linarith [second_log]

/-- The logarithm is at most 25x/12 on the interval used to majorize the integral. -/
lemma log_majorant {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/3) :
    log ((1+x)/(1-x)) ≤ (25/12)*x := by
  have h := Real.log_div_le_sum_range_add h0 (by linarith) 3
  norm_num [Finset.sum_range_succ] at h
  have hx2 : x^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ h0 h1 2
  have hx4 : x^4 ≤ (1/3:ℝ)^4 := pow_le_pow_left₀ h0 h1 4
  have hx6 : x^6 ≤ (1/3:ℝ)^6 := pow_le_pow_left₀ h0 h1 6
  have hx3 := mul_le_mul_of_nonneg_right hx2 h0
  have hx5 := mul_le_mul_of_nonneg_right hx4 h0
  have hx7 := mul_le_mul_of_nonneg_right hx6 h0
  have ht : x^7 / (1-x^2) ≤ ((1/3:ℝ)^6*x) / (8/9) := by
    exact div_le_div₀ (by positivity) (by simpa only [pow_succ] using hx7)
      (by norm_num) (by linarith)
  linarith

def thirdIntegral : ℝ := ∫ v in 3..(500/127:ℝ), log (v-2)/(v-1)

def major (v : ℝ) : ℝ := (25/12)*((v-3)/(v-1))/(v-1)

def primitive (v : ℝ) : ℝ := (25/12)*(log (v-1)+2/(v-1))

lemma major_bound {v : ℝ} (hv : v ∈ Set.Icc (3:ℝ) (500/127)) :
    log (v-2)/(v-1) ≤ major v := by
  obtain ⟨hl, hu⟩ := hv
  have hp : 0 < v-1 := by linarith
  let x := (v-3)/(v-1)
  have h0 : 0 ≤ x := div_nonneg (by linarith) hp.le
  have h1 : x ≤ 1/3 := by
    exact (div_le_iff₀ hp).mpr (by linarith)
  have he : (1+x)/(1-x) = v-2 := by
    apply (div_eq_iff (by linarith : 1-x ≠ 0)).mpr
    dsimp [x]
    field_simp
    ring
  have h := log_majorant h0 h1
  rw [he] at h
  exact div_le_div_of_nonneg_right h hp.le

lemma primitive_deriv {v : ℝ} (hv : 3 ≤ v) :
    HasDerivAt primitive (major v) v := by
  have h : v-1 ≠ 0 := by linarith
  have ha := (hasDerivAt_id' v).sub_const (1:ℝ)
  have hd := ((ha.log h).add ((hasDerivAt_const v (2:ℝ)).div ha h)).const_mul ((25:ℝ)/12)
  unfold primitive major
  convert hd using 1
  field_simp
  ring

lemma integral_major :
    thirdIntegral ≤ primitive (500/127) - primitive 3 := by
  have hp : (3:ℝ) ≤ 500/127 := by norm_num
  have h1 (x : ℝ) (hx : x ∈ Set.uIcc (3:ℝ) (500/127)) : 3 ≤ x := by
    rw [Set.uIcc_of_le hp] at hx
    exact hx.1
  have hden (x : ℝ) (hx : x ∈ Set.uIcc (3:ℝ) (500/127)) : x-1 ≠ 0 := by
    linarith [h1 x hx]
  have hlog (x : ℝ) (hx : x ∈ Set.uIcc (3:ℝ) (500/127)) : x-2 ≠ 0 := by
    linarith [h1 x hx]
  have den : ContinuousOn (fun v : ℝ => v-1) (Set.uIcc (3:ℝ) (500/127)) :=
    (continuous_id.sub continuous_const).continuousOn
  have hleft : IntervalIntegrable (fun v : ℝ => log (v-2)/(v-1)) volume 3 (500/127) := by
    apply ContinuousOn.intervalIntegrable
    have hl : ContinuousOn (fun v : ℝ => v-2) (Set.uIcc (3:ℝ) (500/127)) :=
      (continuous_id.sub continuous_const).continuousOn
    exact (hl.log hlog).div den hden
  have hright : IntervalIntegrable major volume 3 (500/127) := by
    apply ContinuousOn.intervalIntegrable
    have hr : ContinuousOn (fun v : ℝ => v-3) (Set.uIcc (3:ℝ) (500/127)) :=
      (continuous_id.sub continuous_const).continuousOn
    exact (continuousOn_const.mul (hr.div den hden)).div den hden
  have hder (x : ℝ) (hx : x ∈ Set.uIcc (3:ℝ) (500/127)) :
      HasDerivAt primitive (major x) x :=
    primitive_deriv (h1 x hx)
  exact (intervalIntegral.integral_mono_on hp hleft hright
    (fun _ hv => major_bound hv)).trans_eq
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hright)

theorem four_third_upper : 4 * thirdIntegral < (544:ℝ)/1000 := by
  have h := third_log
  rw [show (373:ℝ)/254 = ((500/127)-1)/(3-1) by norm_num,
      log_div (by norm_num) (by norm_num)] at h
  have hi := integral_major
  norm_num [primitive] at hi h
  linarith

theorem final_margin :
    (1:ℝ)/10 < mainTerm (127/500) (25/128) (57/64) -
      4 * (∫ v in 3..(500/127:ℝ), log (v-2)/(v-1)) := by
  change (1:ℝ)/10 < mainTerm (127/500) (25/128) (57/64) - 4 * thirdIntegral
  linarith [mainTerm_lower, four_third_upper]

#print axioms mainTerm_lower
#print axioms four_third_upper
#print axioms final_margin

end
end GoldbachR65
