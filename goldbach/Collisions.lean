/-
Model: GPT-6 (OpenAI Codex)
Model user: seafire (GitHub @Ununi1)

From a hypothetical second partition, recover the four forced offsets.
A degree-two polynomial gives a lower bound for the number of hits.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Collisions

/-- Both partitions have been written with the smaller summand first.
The pair with the smaller left endpoint is the outer one. -/
theorem shape {p q r s : ℕ} (hs : p+q=r+s) (hp : p<r) (hr : r<s) :
    ∃ a d : ℕ, 0<a ∧ 2*a<d ∧
      q=p+d ∧ r=p+a ∧ s=p+(d-a) ∧ d=q-p := by
  exact ⟨r-p,q-p,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem converse {p a d : ℕ} (ha : 0<a) (hd : 2*a<d) :
    p < p+a ∧ p+a < p+(d-a) ∧ p+(d-a) < p+d ∧
      p+(p+d)=(p+a)+(p+(d-a)) := by omega

theorem side {p q r s : ℕ} (he : p+q=r+s) (h : p<r) :
    s<q ∧ r-p=q-s := by omega

def hits (S : Finset ℕ) (r : ℕ → ℕ) : ℕ :=
  ∑ x ∈ S, if 0 < r x then 1 else 0
def singles (S : Finset ℕ) (r : ℕ → ℕ) : ℕ :=
  ∑ x ∈ S, if r x = 1 then 1 else 0
def mass (S : Finset ℕ) (r : ℕ → ℕ) : ℕ :=
  ∑ x ∈ S, r x
def off (S : Finset ℕ) (r : ℕ → ℕ) : ℕ :=
  ∑ x ∈ S, r x * (r x - 1)

private theorem poly (t r : ℕ) : 2*t*r ≤
    r*(r-1) + t*(t+1)*(if 0 < r then 1 else 0) := by
  by_cases hr : 0 < r
  · simp only [hr, ↓reduceIte, mul_one]
    have h1 : r-1+1=r := by omega
    rcases le_or_gt r t with h|h
    · nlinarith
    · have ht : t+1 ≤ r := by omega
      nlinarith
  · have he : r=0 := by omega
    simp [he]

/-- An integer-valued substitute for the second-moment inequality.
It holds pointwise because (r-t)(r-t-1) is nonnegative at every integer. -/
theorem lower (S : Finset ℕ) (r : ℕ → ℕ) (t : ℕ) :
    2*t*mass S r ≤ off S r + t*(t+1)*hits S r := by
  induction S using Finset.induction_on with
  | empty => simp [hits,mass,off]
  | @insert x S hx ih =>
    simp only [hits, mass, off, Finset.sum_insert hx] at *
    rw [Nat.mul_add, Nat.mul_add (t*(t+1))]
    have h := poly t (r x)
    omega

theorem unique_lower (S : Finset ℕ) (r : ℕ → ℕ) :
    mass S r ≤ singles S r + off S r := by
  induction S using Finset.induction_on with
  | empty => simp [singles,mass,off]
  | @insert x S hx ih =>
    simp only [singles, mass, off, Finset.sum_insert hx] at *
    have point : r x ≤ (if r x=1 then 1 else 0) + r x*(r x-1) := by
      by_cases h : 2 ≤ r x
      · have h' := Nat.mul_le_mul_left (r x) (by omega : 1 ≤ r x-1)
        omega
      · rcases (show r x=0 ∨ r x=1 by omega) with h'|h' <;> simp [h']
    omega

/-- For differences, the right endpoints keep the order of the left ones. -/
theorem diff_side {p q r s d : ℕ} (h1 : q=d+p) (h2 : s=d+r) (h : p<r) :
    q<s ∧ r-p=s-q ∧ d=q-p := by omega

/-- The number of missed counts due to repeats is at most the number
of unordered pairs of distinct witnesses for the same target. -/
theorem overlap_lower (S : Finset ℕ) (r : ℕ → ℕ) :
    2*mass S r ≤ 2*hits S r + off S r := by
  have h := lower S r 1
  omega

end Collisions
#print axioms Collisions.diff_side
#print axioms Collisions.overlap_lower
#print axioms Collisions.shape
#print axioms Collisions.converse
#print axioms Collisions.side
#print axioms Collisions.lower
#print axioms Collisions.unique_lower
