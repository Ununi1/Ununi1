import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Finite steps for R98-joint. GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
The analytic estimates and the quadrature are external. -/
noncomputable section
namespace R98Joint
set_option maxHeartbeats 1000000

theorem budgets {t T : ℝ} (ht : 67/250 ≤ t) (he : t ≤ 83/250)
    (h : 1/2 < T) (hx : 11*T < 6) (hm : 2*T < 2-3*t) :
    let R := T-t
    let v := 2*T-1
    let b := (57/32-2*T)/3
    let d := 1-T
    let y := (2*d-t)/4
    0 < v ∧ v < b ∧ 2*R/3 < b ∧
    (R+2*v)/3 < b ∧ 4*v/3 < b ∧
    (39/16)*T+(17/8)*b < 2 ∧
    y < R-v ∧ T/3 < R ∧ 1/6 < R ∧ R < 3*(1/6) ∧
    y < t ∧ t < 2*y ∧ 2*y < d ∧ d < 3*y ∧
    2/5 < d ∧ y+2*d > 1 ∧
    3*t < 1 ∧ 7*y > 1 ∧ 3*T+t < 2 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem threeFree {x y T t : ℝ} (hx : x ≤ t) (hy : y ≤ t)
    (hs : x+y ≤ T) (hT : 11*T < 6) (hm : 3*T+t < 2) :
    let M := min (T/3) (min x y)
    T+(x+y)/2+M < 1 ∧ T+(x+y)/2+(T-M)/2 < 1 := by
  dsimp only
  rcases le_total x y with h|h
  · rw [min_eq_left h]
    rcases le_total (T/3) x with h'|h'
    · rw [min_eq_left h']; constructor <;> linarith
    · rw [min_eq_right h']; constructor <;> linarith
  · rw [min_eq_right h]
    rcases le_total (T/3) y with h'|h'
    · rw [min_eq_left h']; constructor <;> linarith
    · rw [min_eq_right h']; constructor <;> linarith

theorem fourCorner (v : ℝ) (hv : 0 ≤ v) :
    (1-3*v)*(1+v)^3 ≤ (1+3*v)*(1-v)^3 := by
  have h : 0 ≤ 16*v^3 := mul_nonneg (by norm_num) (pow_nonneg hv _)
  linarith

theorem propagate {A B C H D : ℝ} (h : 2*H ≤ A+B) (hd : B-C ≤ D) :
    2*(H-D/2) ≤ A+C := by linarith

theorem branch {A B D S : ℝ} (h : 1.08955972312 ≤ A+B) (hd : B-D ≤ S)
    (hs : S ≤ 0.08790972312) (ha : A ≤ 1) :
    0.00165 ≤ D := by linarith

theorem weighted {ι : Type*} (I : Finset ι) (w P H : ι → ℝ)
    {a A h : ℝ} (hA : h ≤ A) (ha : ∑ i ∈ I, w i ≤ a)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hp : ∀ i ∈ I, 2*H i ≤ A+P i) :
    a*h + (∑ i ∈ I, w i * (2*H i-h)) ≤ a*A + (∑ i ∈ I, w i * P i) := by
  have he : (∑ i ∈ I, w i * (2*H i-h)) ≤
      (∑ i ∈ I, w i * P i) + (∑ i ∈ I, w i) * (A-h) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hp i hi]) (hw i hi)
  have hu := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hA)
  linarith

theorem mass :
    (0.76746949:ℝ) ≤ 0.76595189 + 0.00151760 ∧
    (-1.565864:ℝ) < 0.76746949 - 7/3 := by norm_num

#print axioms budgets
#print axioms threeFree
#print axioms fourCorner
#print axioms propagate
#print axioms branch
#print axioms weighted
#print axioms mass
end R98Joint
end
