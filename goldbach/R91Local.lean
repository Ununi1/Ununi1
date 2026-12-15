import Mathlib

/- GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
A local counterexample to forced return for seafire's two-sided shifts.
All integers are fixed. No assertion about an exceptional Goldbach number. -/

namespace R91

def valid (n p r s k d : ℕ) : Prop :=
  Even n ∧ p.Prime ∧ r.Prime ∧ s.Prime ∧ p + r*s = n ∧
  n^3 < r^11 ∧ r < s ∧ k.Prime ∧ k^4 ≤ n ∧ n < (2*k)^4 ∧
  3 ∣ s + r ∧ ¬3 ∣ s - r ∧ d = 5*k*(s+r) ∧
  n < 3*(min p (r*s) - d) ∧ 3*(max p (r*s) + d) < 2*n ∧
  (r*s-d).Prime ∧ (r*s+d).Prime

def separated (p q d : ℕ) : Prop :=
  [p,q,p-d,p+d,q-d,q+d].Pairwise Nat.Coprime

set_option maxHeartbeats 2000000 in
theorem validPoint : valid 5081026 2245799 1153 2459 29 523740 := by
  norm_num [valid, Nat.even_iff, min_def, max_def]

theorem separatedPoint : separated 2245799 (1153*2459) 523740 := by
  unfold separated
  decide

theorem splitPoint :
    2245799 - 523740 = 607 * 2837 ∧ 2245799 + 523740 = 839 * 3301 ∧
    Nat.Prime 607 ∧ Nat.Prime 2837 ∧ Nat.Prime 839 ∧ Nat.Prime 3301 ∧
    5081026^2 < 607^5 ∧ 607 < 2837 ∧ 607 < 839 ∧ 839 < 3301 ∧
    ¬Nat.Prime (2245799-523740) ∧ ¬Nat.Prime (2245799+523740) := by
  norm_num

theorem pairFailure :
    ∃ n p r s k d : ℕ, valid n p r s k d ∧ separated p (r*s) d ∧
      n^2 < (p-d).minFac^5 ∧ n^2 < (p+d).minFac^5 ∧
      ¬(Nat.Prime (p-d) ∨ Nat.Prime (p+d)) := by
  refine ⟨5081026,2245799,1153,2459,29,523740,validPoint,separatedPoint,?_⟩
  norm_num

theorem twoReturnsCoprime (p d : ℕ) (hp : p.Prime) (h : d < p) (hd : 0 < d)
    (ho : Odd (p-d)) : (p-d).Coprime (p+d) := by
  have h2 : Nat.Coprime (p-d) 2 := Nat.coprime_two_right.mpr ho
  have hx : Nat.Coprime (p-d) p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have him : (p-d).Coprime (2*p) := h2.mul_right hx
  rw [show 2*p = (p+d) + 1*(p-d) by omega, Nat.coprime_add_mul_right_right] at him
  exact him

#print axioms validPoint
#print axioms separatedPoint
#print axioms splitPoint
#print axioms pairFailure
#print axioms twoReturnsCoprime
end R91
