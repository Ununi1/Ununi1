import Mathlib

/- GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
An entire row in the original fourth-root rule for seafire's two-sided shifts.
No assertion of a counterexample to Goldbach's conjecture. -/

namespace Row95

def N : ℕ := 5001170
def p : ℕ := 2867503
def q : ℕ := 1213 * 1759
def D (k : ℕ) : ℕ := 5 * k * (1759 - 1213)

def step (k : ℕ) : Prop := k.Prime ∧ k^4 ≤ N ∧ N < (2*k)^4

def hit (k : ℕ) : Prop :=
  step k ∧ N < 3 * (min p q - D k) ∧ 3 * (max p q + D k) < 2*N ∧
    Nat.Prime (q-D k) ∧ Nat.Prime (q+D k)

theorem anchor : Even N ∧ Nat.Prime p ∧ Nat.Prime 1213 ∧ Nat.Prime 1759 ∧
    N = p + q ∧ N^3 < 1213^11 ∧ (1213:ℕ) < 1759 ∧
    (3:ℕ) ∣ 1759 - 1213 ∧ ¬ (3:ℕ) ∣ 1759 + 1213 := by
  norm_num [N, p, q, Nat.even_iff]

theorem rangeStep {k : ℕ} (h : step k) : 24 ≤ k ∧ k ≤ 47 := by
  constructor
  · by_contra! hk
    have H := Nat.pow_le_pow_left (show 2*k ≤ 46 by omega) 4
    have hh := h.2.2
    unfold N at hh
    omega
  · by_contra! hk
    have H := Nat.pow_le_pow_left (show 48 ≤ k by omega) 4
    have hh := h.2.1
    unfold N at hh
    omega

set_option maxHeartbeats 3000000 in
theorem allHits (k : ℕ) : hit k ↔ k = 41 ∨ k = 43 := by
  constructor
  · intro h
    obtain ⟨lo, hi⟩ := rangeStep h.1
    have h1 := h.1.1
    have h2 := h.2.2.2.1
    interval_cases k <;> norm_num at h1 <;> norm_num [q,D] at h2 <;> norm_num
  · rintro (rfl|rfl) <;> norm_num [hit, step, N, p, q, D, min_def, max_def]

def split (x a b : ℕ) : Prop :=
  x = a*b ∧ a.Prime ∧ b.Prime ∧ a < b ∧ N^2 < a^5 ∧ ¬ x.Prime

theorem fullSplit :
    split (p-D 41) 647 4259 ∧ split (p+D 41) 887 3359 ∧
    split (p-D 43) 857 3209 ∧ split (p+D 43) 677 4409 := by
  norm_num [split, p, D, N]

def entries : List ℕ :=
  [p,q,p-D 41,p+D 41,q-D 41,q+D 41,p-D 43,p+D 43,q-D 43,q+D 43]

set_option maxHeartbeats 2000000 in
theorem coprime :
    entries.Pairwise Nat.Coprime ∧
    (D 41 :: entries).Pairwise Nat.Coprime ∧ (D 43 :: entries).Pairwise Nat.Coprime := by
  decide

theorem noReturn (k : ℕ) (h : hit k) : ¬ (Nat.Prime (p-D k) ∨ Nat.Prime (p+D k)) := by
  rcases (allHits k).mp h with rfl | rfl <;> norm_num [p,D]

#print axioms anchor
#print axioms rangeStep
#print axioms allHits
#print axioms fullSplit
#print axioms coprime
#print axioms noReturn
end Row95
