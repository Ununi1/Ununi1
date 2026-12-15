import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- R92. GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
Finite inequalities. The sieve integrals and distribution estimates are external. -/

noncomputable section
namespace R92Joint
set_option maxHeartbeats 1000000

/- Apply to D or -A, restricted to the relevant half-line. -/
theorem shifted {F : ℝ → ℝ} {a x y u v d : ℝ}
    (hF : ∀ s t, a ≤ s → s ≤ t → F s ≤ F t)
    (hstep : ∀ s t r, a ≤ s → s ≤ t → 0 ≤ r →
      F (t+r)-F t ≤ F (s+r)-F s)
    (hx : a ≤ x) (hu : x ≤ u) (hv : v ≤ y) (hd : 0 ≤ d) (he : d ≤ y-x) :
    F (max v (u+d))-F u ≤ F y-F x := by
  by_cases h : v ≤ u+d
  · rw [max_eq_right h]
    exact (hstep x u d hx hu hd).trans
      (sub_le_sub (hF (x+d) y (by linarith) (by linarith)) le_rfl)
  · rw [max_eq_left (by linarith : u+d ≤ v)]
    exact sub_le_sub (hF v y (by linarith) hv) (hF x u hx hu)

theorem mark {x t u : ℝ} (hx : 1/6 ≤ x) (ht : x < t)
    (hm : t ≤ 25/128) (he : t+3*u < (1+t)/2) :
    let R := (1-t)/2
    u < x ∧ 2*t < R ∧ R < 3*x := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem splitGain {A B C : ℝ} (h : 0 ≤ B) :
    (A+(A+B+C))/2 ≤ A+B+C/2 := by linarith

theorem weightedGain {γ A B l r : ℝ}
    (h₁ : γ-A < l) (h₂ : γ-B < r) :
    γ-(A+B)/2 < (l+r)/2 := by linarith

theorem central :
    (0.89011:ℝ) < (3.66516292749+1.71771361154)/2 -
      (0.502699+0.498088)/2 - 3.380115*0.38487708268 := by norm_num

theorem fifth : (0.56720:ℝ) = 2*0.85080/3 := by norm_num

theorem cutoff :
    (0.18886617:ℝ) < 0.98744731519 - 0.498088 - 3.380115 * 0.08890027117 := by
  norm_num

theorem expPoly {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (h : x < 1 + y + y^2/2 + y^3/6 + y^4/24 + y^5/120) :
    Real.log x < y := by
  rw [Real.log_lt_iff_lt_exp hx]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg hy 6)
  convert h using 1
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem tail :
    (0.000041:ℝ) < 0.18886617 - 3.380115 *
      Real.log ((0.2791*(1-0.268))/(0.268*(1-0.2791))) := by
  have h : Real.log ((0.2791*(1-0.268))/(0.268*(1-0.2791))) <
      0.1888242 / 3.380115 := by
    apply expPoly <;> norm_num
  linarith

theorem remainder :
    (0.65996167:ℝ) < 0.65805482216+0.00190685774 ∧
    (-1.673372:ℝ) < 0.65996167 - 7/3 := by norm_num

#print axioms shifted
#print axioms mark
#print axioms splitGain
#print axioms weightedGain
#print axioms central
#print axioms fifth
#print axioms cutoff
#print axioms expPoly
#print axioms tail
#print axioms remainder

end R92Joint
end
