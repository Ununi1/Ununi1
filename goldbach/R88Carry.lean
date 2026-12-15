import Mathlib

/- GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
R88. The deterministic test for a common block colour.
Integer division by a positive denominator is floor division. -/
namespace BlockColour

theorem power_residue (k : ℕ) :
    (2 : ℤ) ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Int.mul_emod, ih]
    split <;> split <;> omega

theorem borrow (m u B : ℤ) (hB : 0 < B) (hu : 0 < u) (hub : u ≤ B) :
    (m - u) / B = m / B - if m % B < u then 1 else 0 := by
  have h₁ := Int.emod_nonneg m hB.ne'
  have h₂ := Int.emod_lt_of_pos m hB
  have h₃ := Int.emod_add_mul_ediv m B
  rw [mul_comm B (m / B)] at h₃
  rw [Int.ediv_eq_iff_of_pos hB]
  split <;> simp only [sub_mul, one_mul, zero_mul] <;> omega

theorem colour_iff (m : ℤ) (e t f : ℕ) (he : e ≤ t) (hf : t ≤ f) :
    ((m - (2 : ℤ)^e) / 2^t) % 3 = ((m - (2 : ℤ)^f) / 2^t) % 3 ↔
      m % 2^t < (2 : ℤ)^e ∧ Even (f - t) := by
  have ht : 0 < (2 : ℤ)^t := by positivity
  have hu : (2 : ℤ)^e ≤ 2^t := pow_le_pow_right₀ (by norm_num) he
  have hpower : (2 : ℤ)^f = 2^(f-t) * 2^t := by
    rw [← pow_add, Nat.sub_add_cancel hf]
  have hr := power_residue (f - t)
  rw [borrow m _ _ ht (by positivity) hu, hpower, Int.sub_mul_ediv_right _ _ ht.ne',
    Nat.even_iff]
  split at hr <;> split <;> omega

#print axioms power_residue
#print axioms borrow
#print axioms colour_iff

end BlockColour
