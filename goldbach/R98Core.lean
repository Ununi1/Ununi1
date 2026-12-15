import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Finite estimates for R98. GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
The distribution theorem and the sieve integral estimates are external. -/
noncomputable section
namespace R98
set_option maxHeartbeats 1000000

theorem budgets {t T : ℝ} (ht : 27/125 ≤ t) (he : t ≤ 67/250)
    (h : 109/200 < T) (hx : 7*T < 121/32+t) (hm : 4*T < 3*(1-t)) :
    let R := T-t
    let v := 2*T-1
    let b := (57/32-2*T)/3
    let y := (1-t)/4
    0 < v ∧ v < b ∧ b < R ∧
    (R+2*v)/3 < b ∧ 4*v/3 < b ∧
    (39/16)*T+(17/8)*b < 2 ∧
    y < R-v ∧ T/3 < y ∧ T/3 < R ∧
    y < t ∧ t < 2*y ∧ 2*y < 1-T ∧ 1-T < 3*y ∧
    3*y+(1-T) > 1 ∧ y+2*(1-T) > 1 ∧
    3*t < 1 ∧ 6*y > 1 ∧ 2*t < T ∧
    91/200 - T/3 > t ∧ 91/200 + 2*t < 1 ∧
    0 < b/2 ∧ b/2 < 1/6 ∧ 2*(b/2) < R ∧ R < 4*(b/2) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem singleBudget {t T : ℝ} (ht : 27/125 ≤ t) (_he : t ≤ 6/25)
    (h : 109/200 < T) (_hx : 7*T < 121/32+t) (hm : T+t < 4/5) :
    let R := T-t
    let y : ℝ := 1/5
    4*T < 3*(1-t) ∧ y < R-(2*T-1) ∧ R/2 < y ∧ 9/20 - R/2 > t ∧
    9/20 + 2*t < 1 ∧ 2*y < 1-T ∧ 1-T < 3*y ∧
    3*y+(1-T) > 1 ∧ y+2*(1-T) > 1 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem prefixBudget {s x R v b : ℝ}
    (h : s < v) (h₃ : (R+2*v)/3 < b) (h₄ : 4*v/3 < b)
    (rank : s+x ≤ b ∨ s+3*x ≤ R ∨ 3*x ≤ s) : s+x ≤ b := by
  rcases rank with h₁|h₂|h₅ <;> linarith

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

def validPrefix (xs : List ℝ) (R b : ℝ) : Prop :=
  ∀ (ys : List ℝ) (x : ℝ) (zs : List ℝ), xs = ys ++ x :: zs →
    ys.sum+x ≤ b ∨ ys.sum+3*x ≤ R ∨ 3*x ≤ ys.sum

theorem choose (xs : List ℝ) {R b v p : ℝ}
    (h₃ : (R+2*v)/3 < b) (h₄ : 4*v/3 < b)
    (hs : squares xs (R-p))
    (hv : p < v) (ht : v ≤ p + xs.sum)
    (hp : ∀ (ys : List ℝ) (x : ℝ) (zs : List ℝ), xs = ys ++ x :: zs →
        p+ys.sum+x ≤ b ∨ p+ys.sum+3*x ≤ R ∨ 3*x ≤ p+ys.sum) :
    ∃ ys zs : List ℝ, xs = ys ++ zs ∧ v ≤ p + ys.sum ∧
      p + ys.sum ≤ b ∧ squares zs (R-(p+ys.sum)) := by
  induction xs generalizing p with
  | nil => simp at ht; linarith
  | cons x xs ih =>
    rw [squares] at hs
    rw [List.sum_cons] at ht
    have hi : squares xs (R-(p+x)) := by
      rw [show R-(p+x)=R-p-x by ring]
      exact hs.2
    by_cases h : v ≤ p+x
    · have hr := hp [] x xs rfl
      simp only [List.sum_nil,add_zero] at hr
      exact ⟨[x],xs,rfl,by simpa,by simpa using prefixBudget hv h₃ h₄ hr,by simpa using hi⟩
    have hnext : ∀ (ys : List ℝ) (u : ℝ) (zs : List ℝ), xs = ys ++ u :: zs →
        p+x+ys.sum+u ≤ b ∨ p+x+ys.sum+3*u ≤ R ∨ 3*u ≤ p+x+ys.sum := by
      intro ys u zs he
      have hx := hp (x::ys) u zs (by rw [he]; rfl)
      simpa only [List.sum_cons,add_assoc] using hx
    obtain ⟨ys,zs,he,hl,hu,hq⟩ := ih hi (by linarith) (by linarith) hnext
    refine ⟨x::ys,zs,by rw [he];rfl,?_,?_,?_⟩
    · rw [List.sum_cons]; linarith
    · rw [List.sum_cons]; linarith
    · simpa only [List.sum_cons,add_assoc] using hq

theorem pack (xs : List ℝ) {R b v u : ℝ}
    (hs : squares xs R) (hp : validPrefix xs R b)
    (hv : 0 < v) (h₃ : (R+2*v)/3 < b) (h₄ : 4*v/3 < b)
    (hu : 0 ≤ u) (he : u ≤ R-v) :
    ∃ (w : ℝ) (ys as₁ as₃ : List ℝ), v ≤ w ∧ w ≤ b ∧ 0 ≤ R-u-w ∧
      xs.Perm (ys ++ (as₁ ++ as₃)) ∧ ys.sum ≤ w ∧ as₁.sum ≤ u ∧ as₃.sum ≤ R-u-w := by
  by_cases h : R-u ≤ b
  · have hs' : squares xs (u+(R-u)) := by rw [show u+(R-u) = R by ring]; exact hs
    obtain ⟨a,c,hp',ha,hc⟩ := twoBins xs hu (by linarith) hs'
    refine ⟨R-u,c,a,[],by linarith,h,by linarith,?_,hc,ha,?_⟩
    · rw [List.append_nil]
      exact hp'.trans List.perm_append_comm
    · simp
  by_cases h' : xs.sum < v
  · exact ⟨v,xs,[],[],le_rfl,by linarith,by linarith,by simp,h'.le,by simpa,by simp;linarith⟩
  have hs' : squares xs (R-0) := by simpa using hs
  obtain ⟨ys,zs,hn,hl,hr,ht⟩ := choose xs h₃ h₄ hs' hv (by linarith)
    (by simpa only [zero_add, validPrefix] using hp)
  simp only [zero_add] at hl hr ht
  have ht' : squares zs (u+(R-u-ys.sum)) := by
    rw [show u+(R-u-ys.sum) = R-ys.sum by ring]
    exact ht
  obtain ⟨a,c,hq,ha,hc⟩ := twoBins zs hu (by linarith) ht'
  refine ⟨ys.sum,ys,a,c,hl,hr,by linarith,?_,le_rfl,ha,hc⟩
  rw [hn]
  exact hq.append_left ys

theorem lowerRange {t T u : ℝ} (ht : 27/125 ≤ t)
    (hl : (57/64-T)/3 < u) (hu : u < (57/64-t)/6) :
    let D := 57/64-3*u
    109/200 < D ∧ D < T ∧ u < 1/6 ∧ 2*u < D-t-u ∧
    (57/32-2*D)/3 = 2*u := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem combine {R J C : ℝ} (h : R ≠ 0) (h' : J ≠ 0) :
    2*(1+C)/R - 2*C/J = 2/R + 2*(J-R)*C/(R*J) := by
  field_simp
  ring

theorem centralMixed :
    (0.90218:ℝ) < (3.66516292749+1.63860462259)/2 -
      0.5003935 - 3.380115*0.36960316559 := by norm_num

theorem centralSingle :
    (0.89857:ℝ) < (3.66516292749+1.73459047855)/2 -
      0.5003935 - 3.380115*0.38487163399 := by norm_num

theorem endpoint :
    (0.000545:ℝ) < 1.01645647578 - 0.498088 -
      3.380115*0.08890027117 - 0.21733031599 := by norm_num

#print axioms budgets
#print axioms singleBudget
#print axioms prefixBudget
#print axioms twoBins
#print axioms choose
#print axioms pack
#print axioms lowerRange
#print axioms combine
#print axioms centralMixed
#print axioms centralSingle
#print axioms endpoint
end R98
end
