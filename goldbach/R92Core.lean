import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- R92. GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
Finite certificates only. No theorem below assumes or proves
the analytic distribution estimates used in R92.md. -/

noncomputable section
namespace R92
set_option maxHeartbeats 1200000

def cap (t : ℝ) : ℝ := min ((153/32+t)/9) (4/5-t)

theorem splitCap (t : ℝ) :
    cap t = if t ≤ 387/1600 then (153/32+t)/9 else 4/5-t := by
  rw [cap]
  split
  · exact min_eq_left (by linarith)
  · exact min_eq_right (by linarith)

theorem budget {t T : ℝ} (hl : 28/125 ≤ t) (hu : t ≤ 53/200)
    (hT : 53/100 < T) (h : T < cap t) :
    let R := T-t
    let v := 2*T-1
    let b := (2-7/32-2*T)/3
    0 < v ∧ v+R/3 < b ∧ b < R ∧ (39/16)*T+(17/8)*b < 2 ∧
    T-b+v < 1/2 ∧ 1/5 < R-v ∧ 2*t < T ∧ 1/6 < R ∧ R < 3*(1/6) ∧
    R/2 < 1/5 ∧ 9/20-R/2 > t ∧ 9/20+2*t < 1 ∧
    2*(1/5) < 1-T ∧ 3*t < 1 ∧ 3*(1/5)+(1-T) > 1 ∧
    1/5+2*(1-T) > 1 ∧ t < 2*(1/5) ∧ 1-T < 3*(1/5) ∧
    (3/2)*T < 1 ∧ (5/4)*(T+t) < 1 := by
  rw [cap, lt_min_iff] at h
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith [h.1,h.2]

theorem occupied {T u w q₁ q₂ q₃ : ℝ} (h₁ : q₁ ≤ u)
    (h₂ : q₂ ≤ w) (h₃ : q₃ ≤ T-u-w) (hv : 2*T-1 < w)
    (hb : 7/32 + 2*T + 3*w < 2) (_hc : (39/16)*T + (17/8)*w < 2) :
    2*u+q₂+2*q₃ < 1 ∧
    7/32 + u+q₁+5*q₂+2*q₃ < 2 ∧
    (23/16)*u+q₁ + (5-2*(7/32))*q₂ + (39/16)*q₃ < 2 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem empty {T u v b q₁ q₃ : ℝ} (h₁ : q₁ ≤ u)
    (h₃ : u+q₃ ≤ T-b+v) (hv : T-b+v < 1/2) :
    2*u+2*q₃ < 1 ∧
    7/32 + u+q₁+2*q₃ < 2 ∧
    (23/16)*u+q₁ + (39/16)*q₃ < 2 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

/- Non-strict version of R87's two-bin lemma. -/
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
      exact ⟨ys,x::zs,(hp.cons x).trans List.perm_middle.symm,hy, by rw [List.sum_cons]; linarith⟩

theorem crossPrefix (xs : List ℝ) {d R v : ℝ}
    (hs : squares xs d) (hm : ∀ a ∈ xs, a ≤ R/3) (hv : 0 < v)
    (h : v ≤ xs.sum) :
    ∃ ys zs : List ℝ, xs = ys ++ zs ∧ v ≤ ys.sum ∧ ys.sum < v + R/3 ∧
      squares zs (d-ys.sum) := by
  induction xs generalizing d v with
  | nil => simp at h; linarith
  | cons x xs ih =>
    rw [squares] at hs
    rw [List.sum_cons] at h
    by_cases hh : v ≤ x
    · refine ⟨[x],xs,rfl,?_,?_,?_⟩
      · simpa using hh
      · simp only [List.sum_singleton]
        linarith [hm x (List.mem_cons_self ..)]
      · simpa using hs.2
    have ht : ∀ a ∈ xs, a ≤ R/3 := fun a ha => hm a (List.mem_cons_of_mem x ha)
    obtain ⟨ys,zs,hp,hlo,hup,hz⟩ := ih hs.2 ht (show 0 < v-x by linarith) (by linarith)
    refine ⟨x::ys,zs,by rw [hp]; rfl,?_,?_,?_⟩
    · rw [List.sum_cons]; linarith
    · rw [List.sum_cons]; linarith
    · rw [List.sum_cons,show d-(x+ys.sum) = d-x-ys.sum by ring]; exact hz

/- The second group may be empty only when the total left over is small. -/
theorem threeBins (xs : List ℝ) {R u v b : ℝ}
    (hs : squares xs R) (hm : ∀ a ∈ xs, a ≤ R/3)
    (hv : 0 < v) (hb : v + R/3 < b) (hu : 0 ≤ u) (hu' : u ≤ R-v) :
    (xs.sum < v ∧ u < R-b) ∨
    ∃ (w : ℝ) (ys as₁ as₃ : List ℝ), v ≤ w ∧ w ≤ b ∧ 0 ≤ R-u-w ∧
      xs.Perm (ys ++ (as₁ ++ as₃)) ∧ ys.sum ≤ w ∧ as₁.sum ≤ u ∧ as₃.sum ≤ R-u-w := by
  by_cases h : R-u ≤ b
  · right
    have hs' : squares xs (u+(R-u)) := by rw [show u+(R-u) = R by ring]; exact hs
    obtain ⟨a,c,hp,ha,hc⟩ := twoBins xs hu (by linarith) hs'
    refine ⟨R-u,c,a,[],by linarith,h,by linarith,?_,hc,ha,?_⟩
    · rw [List.append_nil]
      exact hp.trans List.perm_append_comm
    · simp
  by_cases h' : xs.sum < v
  · exact .inl ⟨h',by linarith⟩
  right
  obtain ⟨ys,zs,hp,hlo,hup,ht⟩ := crossPrefix xs hs hm hv (le_of_not_gt h')
  have ht' : squares zs (u+(R-u-ys.sum)) := by
    rw [show u+(R-u-ys.sum) = R-ys.sum by ring]
    exact ht
  obtain ⟨a,c,hq,ha,hc⟩ := twoBins zs hu (by linarith) ht'
  refine ⟨ys.sum,ys,a,c,hlo,by linarith,by linarith,?_,le_rfl,ha,hc⟩
  rw [hp]
  exact hq.append_left ys

def V (A B : ℤ) : ℤ := 1 - A - B + A*(A-1)

theorem values :
    V 0 0 = 1 ∧ V 1 0 = 0 ∧ V 0 1 = 0 ∧ V 2 1 = 0 ∧ V 4 3 = 6 := by
  norm_num [V]

theorem cost : (6:ℝ)/(24*6) = 1/24 := by norm_num

theorem diffBudget {T t x y m q : ℝ} (h : T+t < 4/5)
    (hx : x ≤ t) (hy : y ≤ t) (hm : m ≤ (T-t)/2) (hq : q ≤ (T+t)/2) :
    T + (x+y+(y+m))/2 < 1 ∧ T + (x+y+q)/2 < 1 := by
  constructor <;> linarith

theorem central :
    (0.87817:ℝ) < (3.66516292749 + 1.71771361154)/2 - 0.508753 -
      3.389423 * 0.38487708268 := by norm_num

theorem cutoff :
    (0.26126137:ℝ) < 1.12824989146 - 0.505833 - 3.389423 * 0.10655368762 := by
  norm_num

theorem expPoly {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (h : x < 1 + y + y^2/2 + y^3/6 + y^4/24 + y^5/120) :
    Real.log x < y := by
  rw [Real.log_lt_iff_lt_exp hx]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg hy 6)
  convert h using 1
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem tail :
    (0.00042:ℝ) < 0.26126137 - 3.389423 *
      Real.log ((0.27715*(1-0.262))/(0.262*(1-0.27715))) := by
  have h : Real.log ((0.27715*(1-0.262))/(0.262*(1-0.27715))) <
      0.260839 / 3.389423 := by
    apply expPoly <;> norm_num
  linarith

theorem remainder :
    (-1.683525:ℝ) < 0.64980909 - 7/3 := by norm_num

#print axioms splitCap
#print axioms budget
#print axioms occupied
#print axioms empty
#print axioms twoBins
#print axioms crossPrefix
#print axioms threeBins
#print axioms values
#print axioms cost
#print axioms diffBudget
#print axioms central
#print axioms cutoff
#print axioms expPoly
#print axioms tail
#print axioms remainder

end R92
end
