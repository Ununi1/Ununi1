import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- R106 finite estimates. GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
Analytic distribution, sieve functions and cubature are outside this file. -/
noncomputable section
namespace R106

set_option maxHeartbeats 1500000

/- The same two-bin lemma as R98. -/
def squares : List ℝ → ℝ → Prop
  | [], _ => True
  | x :: xs, d => 2*x ≤ d ∧ squares xs (d-x)

theorem twoBins (xs : List ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : squares xs (a+b)) :
    ∃ ys zs : List ℝ, xs.Perm (ys ++ zs) ∧ ys.sum ≤ a ∧ zs.sum ≤ b := by
  induction xs generalizing a b with
  | nil => exact ⟨[], [], .refl [], ha, hb⟩
  | cons x xs ih =>
    rw [squares] at hs
    by_cases h : x ≤ a
    · have ht : squares xs (a-x+b) := by rw [show a-x+b = a+b-x by ring]; exact hs.2
      obtain ⟨ys,zs,hp,hy,hz⟩ := ih (sub_nonneg.mpr h) hb ht
      exact ⟨x::ys,zs,hp.cons x,by rw [List.sum_cons]; linarith,hz⟩
    · have h' : x ≤ b := by linarith [hs.1]
      have ht : squares xs (a+(b-x)) := by rw [show a+(b-x) = a+b-x by ring]; exact hs.2
      obtain ⟨ys,zs,hp,hy,hz⟩ := ih ha (sub_nonneg.mpr h') ht
      exact ⟨ys,x::zs,(hp.cons x).trans List.perm_middle.symm,hy,by rw [List.sum_cons]; linarith⟩

/- A selected sublist need not be a prefix. -/
theorem pack (xs ys zs : List ℝ) {R v b u : ℝ}
    (hp : xs.Perm (ys ++ zs)) (hf : squares xs R)
    (hs : squares zs (R-ys.sum)) (hl : v ≤ ys.sum) (hh : ys.sum ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : u ≤ R-v) :
    ∃ (w : ℝ) (q₂ q₁ q₃ : List ℝ), v ≤ w ∧ w ≤ b ∧ 0 ≤ R-u-w ∧
      xs.Perm (q₂ ++ (q₁ ++ q₃)) ∧ q₂.sum ≤ w ∧ q₁.sum ≤ u ∧ q₃.sum ≤ R-u-w := by
  by_cases h : R-u ≤ b
  · have hs' : squares xs (u+(R-u)) := by rw [show u+(R-u) = R by ring]; exact hf
    obtain ⟨a,c,hp',ha,hc⟩ := twoBins xs hu (by linarith) hs'
    refine ⟨R-u,c,a,[],by linarith,h,by linarith,?_,hc,ha,?_⟩
    · rw [List.append_nil]
      exact hp'.trans List.perm_append_comm
    · simp
  have ht : squares zs (u+(R-u-ys.sum)) := by
    rw [show u+(R-u-ys.sum) = R-ys.sum by ring]
    exact hs
  obtain ⟨a,c,hq,ha,hc⟩ := twoBins zs hu (by linarith) ht
  exact ⟨ys.sum,ys,a,c,hl,hh,by linarith,hp.trans (hq.append_left ys),le_rfl,ha,hc⟩

theorem budgets {t r T w : ℝ} (_ht : 25/128 ≤ t) (ht' : t ≤ r)
    (ho : 1/5 ≤ r) (he : r ≤ 61/250)
    (h : 109/200 < T) (hx : 2*T < 1+w)
    (hw : T < 57/64-3*w/2) (hm : 4*T < 3*(1-r)) :
    let R := T-t
    let v := 2*T-1
    let b := (57/32-2*T)/3
    let y := (1-r)/4
    0 < v ∧ v < w ∧ w < b ∧ b < R ∧
    (39/16)*T+(17/8)*b < 2 ∧
    y < R-v ∧ T/3 < y ∧ T/3 < R ∧
    y ≤ r ∧ r < 2*y ∧ 2*y < 1-T ∧ 1-T < 3*y ∧
    3*y+(1-T) > 1 ∧ y+2*(1-T) > 1 ∧
    4*r < 1 ∧ 6*y > 1 ∧ 2*t < T ∧
    91/200 - T/3 > r ∧ 91/200 + 2*r < 1 ∧
    3*T/2 < 1 ∧ 1-T > 2/5 ∧ T < 153/256 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem extend {R s u : ℝ} (hu : u < s) (ha : 3*s < R) (hs : 0 < s) :
    2*s < R ∧ s+2*u < R := by constructor <;> linarith

theorem sizeGain {A B t s u : ℝ} (ha : A ≠ 0) (hb : B ≠ 0)
    (ht : t ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) :
    2*(1/(A/u)-1/(B/u))/(t*s*u^2) = 2*(B-A)/(t*s*u*A*B) := by
  field_simp

theorem numerical :
    (0.91176:ℝ) < (3.66516292749+1.63860462259)/2 -
      0.5003935 - 3.380115*0.36960316559 + 0.01914390354301/2 ∧
    (1.10870362:ℝ) < 1.08955972312 + 0.01914390354301 ∧
    (0.78444835:ℝ) < 0.77637332 + 0.00807503527670 ∧
    (-1.548885:ℝ) < 0.77637332 + 0.00807503527670 - 7/3 := by norm_num

theorem anchors {A P S D : ℝ} (h : 1.10870362 ≤ A+P)
    (he : P-D ≤ S) (hs : S ≤ 0.08790972312) (ha : A ≤ 1) :
    0.02079 ≤ D := by linarith

#print axioms twoBins
#print axioms pack
#print axioms budgets
#print axioms extend
#print axioms sizeGain
#print axioms numerical
#print axioms anchors
end R106
end
