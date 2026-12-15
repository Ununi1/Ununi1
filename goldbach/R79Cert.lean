import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/- R79. GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
Exact integer checks and a real scalar implication. The analytic estimates
used to reach the hypotheses of combine are discussed separately. -/
namespace R79

def table : List ℤ :=
  [-213334, -227879, -243810, -261334, -280702, -302223, -326275, -350831,
   96229, 125947, 136040, 136040, 123009, 104385, 78340, 74016,
   227644, 227644, 220163, 199719, 175163, 151111, 130666, 123185,
   276814, 276814, 263880, 246445, 227821, 214790, 224883, 254600,
   601966, 677105, 677105, 653052, 631532, 612163, 594640, 578709,
   554153, 539607, 515555, 494035, 474666, 457142, 441212, 426666]

def a (i : ℕ) : ℤ := table[i]?.getD 0

-- The two endpoints of the affine left hand side use t = i and t = i+1.
def good (i t : ℕ) : Bool :=
  let w := (48 - (t : ℤ)) * a i + (t : ℤ) * a (47 - i) + 9600000
  if i < 8 then decide (w ≤ 0)
  else decide (w * (i + 1 : ℤ) * (47 - (i : ℤ)) ≤ 11059200000)

theorem endpoints :
    (List.range 24).all (fun i => good i i && good i (i + 1)) = true := by
  decide +kernel

def layer (sg : ℤ) (r : ℕ) : ℤ :=
  ((List.range (r+1)).map fun i =>
    ((List.range (r+1-i)).map fun j =>
        max 0 (sg * (a i + a j + a (r-i-j)))).sum).sum

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
theorem masses :
    table.length = 48 ∧ (table.map Int.natAbs).sum = 15451044 ∧
    layer (-1) 46 + layer (-1) 47 = 495189 ∧
    layer 1 46 + layer 1 47 = 564823437 := by
  decide +kernel

theorem signStep (f b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    -(max f 0) * (b + c - 2) - 2 * max (-f) 0 ≤ f * (2 - b) := by
  rcases le_total f 0 with hf | hf
  · rw [max_eq_right hf, max_eq_left (neg_nonneg.mpr hf)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hf hb]
  · rw [max_eq_left hf, max_eq_right (neg_nonpos.mpr hf)]
    nlinarith [mul_nonneg hf hc]

-- T denotes a limiting normalized mass. R is the limiting normalized
-- progression error. D is the sum of the three splitting terms.
theorem combine (T R D : ℝ)
    (hp : 2 - 495189 / (3 * 48^2 * 100000 : ℝ) + D ≤ T)
    (he : R - D ≤ 80 / 100000 *
      (1 + 15451044 / (48 * 100000) + 564823437 / (2 * 48^2 * 100000))
      + 504 / 10000000 + 360000 / (100000 : ℝ)^2) :
    19948 / 10000 < T - R ∧ (-14 / 1000 ≤ R → 99 / 50 < T) := by
  constructor
  · linarith
  · intro hr
    linarith

end R79
#print axioms R79.endpoints
#print axioms R79.masses
#print axioms R79.signStep
#print axioms R79.combine
