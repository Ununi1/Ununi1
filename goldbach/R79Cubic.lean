import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/- R79, cubic weight. GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
The integer table, ordered slices, and the final real inequalities are verified
here. Analytic estimates and limiting operations are in the accompanying text. -/
namespace R79Cubic

def table : List ℤ :=
  [-208885, -218974, -230437, -243482, -258358, -275229, -294460, -316490,
   617230, 562229, 514874, 472607, 433553, 396255, 361281, 352034,
   313689, 278028, 275228, 271696, 262687, 257434, 250145, 247345,
   552654, 578567, 605825, 643831, 685302, 751100, 839551, 847866,
   841863, 969651, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000,
   712229, 697678, 686215, 676127, 661251, 648206, 636742, 626654]

def a (i : ℕ) : ℤ := table[i]?.getD 0

def good (i t : ℕ) : Bool :=
  let w := (48 - (t : ℤ))^2 * a i + (t : ℤ)^2 * a (47 - i) + 460800000
  if i < 8 then decide (w ≤ 0)
  else decide (w * (i + 1 : ℤ) * (47 - (i : ℤ)) ≤ 530841600000)

theorem endpoints :
    (List.range 24).all (fun i =>
      decide (0 ≤ a i + a (47-i)) && good i i && good i (i + 1)) = true := by
  decide +kernel

theorem norms :
    table.length = 48 ∧ table.all (fun z => decide (z.natAbs ≤ 1000000)) = true ∧
    (table.map Int.natAbs).sum = 26573942 ∧
    ((List.range 48).map fun i => (95 - 2*i) * (a i).natAbs).sum = 1016942884 := by
  decide +kernel

def layer (r : ℕ) : ℤ :=
  ((List.range (r+1)).map fun i =>
    ((List.range (r+1-i)).map fun j =>
      ((List.range (r+1-i-j)).map fun k =>
        max 0 (-(a i + a j + a k + a (r-i-j-k)))).sum).sum).sum

set_option maxRecDepth 4000 in
set_option maxHeartbeats 65000000 in
theorem slices :
    layer 47 = 25938372 ∧ layer 46 = 30686764 ∧ layer 45 = 43004384 := by
  decide +kernel

-- D includes the full single-mark cubic term and the unmarked quadratic term.
theorem combine (T R D : ℝ)
    (hp : 2 - (25938372 + 4 * 30686764 + 43004384) /
      (3 * 48^3 * 100000 : ℝ) + D ≤ T)
    (he : R - D ≤ 38 / 100000
      + 114 / 100000 * (1016942884 / (2 * 48^2 * 100000))
      + 400 / (100000 : ℝ)^2 * (26573942 / (48 * 100000))
      + 80 / 10000000 + 80 * (50 / (100000 : ℝ))^3 / 3) :
    199131 / 100000 < T - R ∧ (-11 / 1000 ≤ R → 99 / 50 < T) := by
  constructor
  · linarith
  · intro hr
    linarith

end R79Cubic
#print axioms R79Cubic.endpoints
#print axioms R79Cubic.norms
#print axioms R79Cubic.slices
#print axioms R79Cubic.combine
