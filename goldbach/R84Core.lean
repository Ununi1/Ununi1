import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- R84. Exact divisor identities for a prime-power mark.
GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
The analytic estimates are in the accompanying text. -/

noncomputable section
namespace R84
open ArithmeticFunction Finset Nat
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

abbrev AF := ArithmeticFunction ℝ
abbrev Mob : AF := μ
abbrev Z : AF := ζ

def D (f : AF) : AF := f.pmul ArithmeticFunction.log

@[simp] theorem D_apply (f : AF) (n : ℕ) :
    D f n = f n * Real.log n := rfl

theorem deriv (f g : AF) : D (f * g) = D f * g + f * D g := by
  ext n
  simp only [D_apply, add_apply, ArithmeticFunction.mul_apply, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro ab hab
  obtain ⟨hab',hn⟩ := Nat.mem_divisorsAntidiagonal.mp hab
  have h : ab.1 * ab.2 ≠ 0 := hab' ▸ hn
  have ha : ab.1 ≠ 0 := left_ne_zero_of_mul h
  have hb : ab.2 ≠ 0 := right_ne_zero_of_mul h
  rw [← hab', Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring

theorem first : D Mob * Z = -Λ := by
  ext n
  rw [coe_mul_zeta_apply, neg_apply]
  exact sum_moebius_mul_log_eq

theorem DZ : D Z = ArithmeticFunction.log := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [D_apply]
  change (((ArithmeticFunction.zeta n : ℕ) : ℝ) * Real.log n) = Real.log n
  rw [zeta_apply_ne hn, Nat.cast_one, one_mul]

theorem second : D (D Mob) * Z = Λ * Λ - D Λ := by
  have u := deriv (D Mob) Z
  rw [first, DZ, ← vonMangoldt_mul_zeta, mul_left_comm (D Mob) Λ, first] at u
  have h : D (-Λ) = -D Λ := by ext; simp
  rw [h] at u
  calc
    _ = (D (D Mob) * Z + Λ * -Λ) - Λ * -Λ := by ring
    _ = _ := by rw [← u]; ring

theorem marked (M : AF) : D (M * Mob) * Z = D M - M * Λ := by
  have u := deriv (M * Mob) Z
  rw [mul_assoc, show Mob * Z = 1 by exact coe_moebius_mul_coe_zeta, mul_one,
    DZ, ← vonMangoldt_mul_zeta] at u
  have h : M * Mob * (Λ * Z) = M * Λ := by
    rw [mul_assoc, mul_left_comm Mob, show Mob * Z = 1 by exact coe_moebius_mul_coe_zeta, mul_one]
  rw [h] at u
  exact eq_sub_of_add_eq u.symm

def weight (L : ℝ) (M : AF) : AF :=
  (L^2) • Mob - (3*L) • D Mob + (2 : ℝ) • D (D Mob) -
    (2*L) • (M * Mob) + (4 : ℝ) • D (M * Mob)

theorem weight_value (L : ℝ) (M : AF) (n : ℕ) :
    weight L M n = (L - 2*Real.log n) *
      ((L - Real.log n) * (μ n : ℝ) - 2 * (M * Mob) n) := by
  simp only [weight, add_apply, sub_apply, smul_apply, smul_eq_mul, D_apply, Mob, intCoe_apply]
  ring

theorem smul_Z (a : ℝ) (f : AF) : (a • f) * Z = a • (f * Z) := by
  ext n
  simp only [Z, coe_mul_zeta_apply, smul_apply, Finset.smul_sum]

theorem sum_weight (L : ℝ) (M : AF) (q : ℕ) (hq : q ≠ 1) (hm : M q = 0) :
    ∑ n ∈ q.divisors, weight L M n =
      (3*L - 2*Real.log q) * Λ q + 2 * (Λ * Λ) q - 4 * (M * Λ) q := by
  rw [← coe_mul_zeta_apply]
  change (weight L M * Z) q = _
  simp only [weight, sub_mul, add_mul, smul_Z, first, second, marked,
    mul_assoc M Mob Z, show Mob * Z = 1 by exact coe_moebius_mul_coe_zeta, mul_one]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, neg_apply, D_apply,
    hm, ArithmeticFunction.one_apply, ite_eq_right hq]
  ring



def low (z : ℕ) : AF :=
  ⟨fun n => if n ≤ z then Λ n else 0, by simp⟩

theorem low_zero {z q : ℕ} (hz : z < q) : low z q = 0 := by
  change (if q ≤ z then Λ q else 0) = 0
  exact ite_eq_right (not_le.mpr hz)

theorem low_sq {z q : ℕ} (hz : z*z < q) : (low z * low z) q = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero ?_
  intro ab hab
  have h := (Nat.mem_divisorsAntidiagonal.mp hab).1
  by_cases ha : z < ab.1
  · rw [low_zero ha, zero_mul]
  have hb : z < ab.2 := by
    by_contra! hb
    exact hz.not_ge (h ▸ Nat.mul_le_mul (not_lt.mp ha) hb)
  rw [low_zero hb, mul_zero]

theorem rough_identity (L : ℝ) (z q : ℕ) (hq : 1 < q) (hz : z*z < q) :
    ∑ n ∈ q.divisors, weight L (low z) n =
      (3*L - 2*Real.log q) * Λ q +
        2 * ((Λ - low z) * (Λ - low z)) q := by
  have zq : z < q := by
    by_cases hz' : z = 0
    · omega
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz')) hz
  rw [sum_weight _ _ _ hq.ne' (low_zero zq), sub_mul Λ (low z), mul_sub, mul_sub,
    mul_comm Λ (low z)]
  simp only [sub_apply, low_sq hz]
  ring

theorem two_factor (x y : ℝ) (hs : x+y ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4*x*y ≤ 1 := by
  nlinarith [sq_nonneg (x-y)]

theorem transfer (T R : ℝ) (h : 7/3 + R ≤ T) (hr : -(353/1000) ≤ R) :
    99/50 < T := by linarith

end R84
#print axioms R84.deriv
#print axioms R84.first
#print axioms R84.second
#print axioms R84.marked
#print axioms R84.weight_value
#print axioms R84.sum_weight
#print axioms R84.low_sq
#print axioms R84.rough_identity
#print axioms R84.two_factor
#print axioms R84.transfer
