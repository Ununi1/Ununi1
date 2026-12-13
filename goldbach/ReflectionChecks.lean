import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite identities and a numerical implication in R20.
The hypotheses of ninetyFive contain the analytic bounds as assumptions.
Model: GPT-6 (OpenAI Codex). Model user: seafire (@Ununi1).
-/

namespace ReflectionChecks

variable {K : Type*} [CommRing K]

def pairs (N : ℕ) (I : Finset ℕ) (f g : ℕ → K) : K :=
  ∑ n ∈ I, f n * g (N - n)

theorem reflect (N : ℕ) (I : Finset ℕ) (f g : ℕ → K)
    (closed : ∀ n ∈ I, N - n ∈ I) (bound : ∀ n ∈ I, n ≤ N) :
    pairs N I f g = pairs N I g f := by
  unfold pairs
  refine Finset.sum_nbij' (fun n => N - n) (fun n => N - n) closed closed
    (fun n hn => Nat.sub_sub_self (bound n hn))
    (fun n hn => Nat.sub_sub_self (bound n hn)) ?_
  intro n hn
  rw [Nat.sub_sub_self (bound n hn), mul_comm]

theorem right_add (N : ℕ) (I : Finset ℕ) (f g h : ℕ → K) :
    pairs N I f (g + h) = pairs N I f g + pairs N I f h := by
  simp only [pairs, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem left_add (N : ℕ) (I : Finset ℕ) (f g h : ℕ → K) :
    pairs N I (f + g) h = pairs N I f h + pairs N I g h := by
  simp only [pairs, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Holds for arbitrary weights. Set p and b to the two indicator functions. -/
theorem two_identities (N : ℕ) (I : Finset ℕ) (p b : ℕ → K)
    (closed : ∀ n ∈ I, N - n ∈ I) (bound : ∀ n ∈ I, n ≤ N) :
    pairs N I p p = pairs N I b b + pairs N I p (p+b) - pairs N I b (p+b) ∧
    pairs N I p p = pairs N I b b + 2 * pairs N I p (p+b) - pairs N I (p+b) (p+b) := by
  have symm := reflect N I b p closed bound
  constructor
  · rw [right_add, right_add, symm]
    ring
  · rw [left_add, right_add, right_add, symm]
    ring

/-- The fixed error margin leaves PR >= 4.865 X and BR <= 4.957 b X. -/
theorem ninetyFive [LinearOrder K] [IsStrictOrderedRing K]
    (pp bb pr br b X : K) (hx : 0 < X) (hb : 39118 ≤ 10000 * b)
    (id : pp = bb + pr - br)
    (low : 4865 * X ≤ 1000 * pr) (high : 1000 * br ≤ 4957 * b * X)
    (target : 95 * b^2 * X ≤ 100 * bb) :
    11 * X < 1000 * pp := by
  have hl := mul_le_mul_of_nonneg_right hb hx.le
  have ht := mul_nonneg (sq_nonneg (10000*b - 39118)) hx.le
  linarith only [hl, ht, id, low, high, target, hx]

#print axioms reflect
#print axioms two_identities
#print axioms ninetyFive

end ReflectionChecks
