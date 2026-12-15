import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- R84. A linear divisor kernel with an arbitrary marked term.
GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
The proof treats finite sums. It does not use distribution assumptions. -/

noncomputable section
namespace BandMark
open ArithmeticFunction Finset Nat
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
abbrev AF := ArithmeticFunction ℝ
abbrev Mob : AF := μ
abbrev Z : AF := ζ
def D (f : AF) : AF := f.pmul ArithmeticFunction.log
theorem D_apply (f : AF) (n : ℕ) :
    D f n = f n * Real.log n := rfl

theorem derivative (f g : AF) : D (f * g) = D f * g + f * D g := by
  ext n
  simp only [D_apply, add_apply, ArithmeticFunction.mul_apply, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro ab hab
  obtain ⟨e,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hab
  have h : ab.1 * ab.2 ≠ 0 := e ▸ hn
  have ha : ab.1 ≠ 0 := left_ne_zero_of_mul h
  have hb : ab.2 ≠ 0 := right_ne_zero_of_mul h
  rw [← e, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring

theorem linear (L : ℝ) (A : AF) (q : ℕ) :
    (∑ m ∈ q.divisors, (L - 2*Real.log m) * (A * Mob) m) =
      (L - 2*Real.log q)*A q + 2*(A * Λ) q := by
  have h : A * Mob * Z = A := by
    rw [mul_assoc, show Mob * Z = 1 by exact coe_moebius_mul_coe_zeta, mul_one]
  have d : D Z = Λ * Z := by
    rw [show Λ * Z = ArithmeticFunction.log by exact vonMangoldt_mul_zeta]
    ext n
    by_cases hn : n = 0
    · simp [hn]
    rw [D_apply]
    change (((ArithmeticFunction.zeta n : ℕ) : ℝ) * Real.log n) = Real.log n
    rw [zeta_apply_ne hn, Nat.cast_one, one_mul]
  have e := derivative (A * Mob) Z
  rw [h, d, ← mul_assoc, mul_comm (A * Mob) Λ, mul_assoc Λ, h, mul_comm Λ] at e
  have h' : D (A * Mob) * Z = D A - A * Λ := by exact eq_sub_of_add_eq e.symm
  have aux (m : ℕ) : (L - 2*Real.log m) * (A * Mob) m =
      L * (A * Mob) m - 2 * D (A * Mob) m := by rw [D_apply]; ring
  simp only [aux, sum_sub_distrib, ← mul_sum, ← coe_mul_zeta_apply]
  change L * (A * Mob * Z) q - 2 * (D (A * Mob) * Z) q = _
  rw [h, h', sub_apply, D_apply]; ring

theorem count (L : ℝ) (M : AF) (q : ℕ) (hq : q ≠ 1) (hM : M q = 0) :
    (∑ m ∈ q.divisors, (L - 2*Real.log m) * ((μ m : ℝ) + (M * Mob) m)) =
      2*Λ q + 2*(M * Λ) q := by
  have h := linear L (1+M) q
  simp only [add_mul, one_mul, add_apply, ArithmeticFunction.one_apply, ite_eq_right hq,
    hM, zero_add, mul_zero, Mob, intCoe_apply] at h
  rw [mul_add] at h
  exact h

theorem contribution (x y : ℝ) (h : x ≤ 1/2) (h' : x + y ≤ 1) (h0 : 0 ≤ y) :
    0 ≤ y / (1 - x) ∧ y / (1 - x) ≤ 1 ∧
    1 - y / (1 - x) ≤ 2 * (1 - (x + y)) := by
  have hp : 0 < 1 - x := by linarith
  refine ⟨div_nonneg h0 hp.le, (div_le_iff₀ hp).2 (by linarith), ?_⟩
  rw [sub_le_comm, le_div_iff₀ hp]
  nlinarith [mul_nonneg (show 0 ≤ 1 - (x+y) by linarith) (show 0 ≤ 1 - 2*x by linarith)]

end BandMark
#print axioms BandMark.derivative
#print axioms BandMark.linear
#print axioms BandMark.count
#print axioms BandMark.contribution
