/-
Model: GPT-6 (OpenAI Codex)
Model user: seafire (GitHub @Ununi1)

Odd prime counts in every open interval (n^2,(n+1)^2).
The left half in the row-matrix question is n = 2*k-1.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OddCells

def cell (n j : ℕ) := n^2+1+n%2+2*j
def inBlock (n x : ℕ) : Prop :=
  n^2 < x ∧ x < (n+1)^2 ∧ x%2=1

private theorem square_parity (n : ℕ) : n^2%2=n%2 := by
  rw [pow_two, Nat.mul_mod]
  rcases (show n%2=0 ∨ n%2=1 by omega) with h|h <;> rw [h]

theorem grid (n x : ℕ) :
    inBlock n x ↔ ∃! j : ℕ, j<n ∧ x=cell n j := by
  have h := square_parity n
  unfold inBlock cell
  rw [show (n+1)^2 = n^2+2*n+1 by ring]
  constructor
  · intro hx
    refine ⟨(x-(n^2+1+n%2))/2, by omega, ?_⟩
    intro j hj
    omega
  · rintro ⟨j, hj, _⟩
    omega

/-- Multiplicity in the matrix. For odd x, all its divisors are odd.
For x in the block its integer square root is n. -/
def mult (n x : ℕ) :=
  ((Finset.range (n+1)).filter fun d => 2 ≤ d ∧ d ∣ x).card

theorem sq {n x : ℕ} (h : inBlock n x) : Nat.sqrt x = n := by
  obtain ⟨hl,hu,_⟩ := h
  apply Nat.le_antisymm
  · by_contra ha
    have h1 : n+1 ≤ Nat.sqrt x := by omega
    have := Nat.le_sqrt'.mp h1
    omega
  · exact Nat.le_sqrt'.mpr hl.le

theorem prime_iff {n x : ℕ} (hn : 1≤n) (h : inBlock n x) :
    x.Prime ↔ mult n x = 0 := by
  have hx : 2 ≤ x := by nlinarith [h.1]
  rw [Nat.prime_def_le_sqrt,sq h]
  unfold mult
  rw [Finset.card_eq_zero]
  constructor
  · rintro ⟨_, hp⟩
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨ha,h1,h2⟩ := Finset.mem_filter.mp ha
    have ht := Finset.mem_range.mp ha
    exact hp _ h1 (by omega) h2
  · intro he
    refine ⟨hx,?_⟩
    intro a h1 h2 hd
    have hh : a ∈ (Finset.range (n+1)).filter (fun d => 2 ≤ d ∧ d ∣ x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h1,hd⟩
    rw [he] at hh
    exact Finset.notMem_empty a hh

def counted (n j : ℕ) : ℕ := if (cell n j).Prime then 1 else 0
def raw (n j : ℕ) : ℕ := mult n (cell n j)
def extra (n j : ℕ) : ℕ := raw n j - 1
def P (n : ℕ) := ∑ j ∈ Finset.range n, counted n j
def S (n : ℕ) := ∑ j ∈ Finset.range n, raw n j
def E (n : ℕ) := ∑ j ∈ Finset.range n, extra n j

private theorem point {n j : ℕ} (hn : 1≤n) (hj : j<n) :
    counted n j + raw n j = 1 + extra n j := by
  have h : inBlock n (cell n j) := by
    apply (grid _ _).mpr
    refine ⟨j,⟨hj,rfl⟩,?_⟩
    intro i hi
    unfold cell at hi
    omega
  unfold counted extra raw
  split
  · rename_i hp
    have := (prime_iff hn h).mp hp
    omega
  · rename_i hp
    have hnz := mt (prime_iff hn h).mpr hp
    omega

theorem all_blocks (n : ℕ) (hn : 1 ≤ n) : P n + S n = n + E n := by
  have h (k : ℕ) (hk : k≤n) :
      (∑ j ∈ Finset.range k, counted n j) + (∑ j ∈ Finset.range k, raw n j) =
        k + (∑ j ∈ Finset.range k, extra n j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      have hx := point (j:=k) hn (by omega)
      specialize ih (by omega)
      omega
  exact h n le_rfl

theorem half_block (k : ℕ) (hk : 1≤k) :
    P (2*k-1) + S (2*k-1) = (2*k-1) + E (2*k-1) :=
  all_blocks _ (by omega)

end OddCells
#print axioms OddCells.grid
#print axioms OddCells.sq
#print axioms OddCells.prime_iff
#print axioms OddCells.all_blocks
#print axioms OddCells.half_block
