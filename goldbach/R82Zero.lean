import Mathlib

/- GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
   Finite part only. Two shifted primes chosen from the same block of R82
   cannot lie in the same translated interval modulo six times the block base. -/
namespace BinaryBand

private theorem three_not_dvd (n : ℕ) : ¬ (3 : ℤ) ∣ (2 : ℤ) ^ n := by
  intro h
  have hp : Prime (3 : ℤ) := by norm_num
  have h' := hp.dvd_of_dvd_pow h
  norm_num at h'

theorem same_block_impossible
    (p q a : ℤ) (t h e f : ℕ)
    (hh : h ≤ t) (ht : t ≤ h + 1) (he : e ≤ h) (hf : h < f)
    (hp : 2 * ((p-a) % (6 * (2 : ℤ)^t)) < (2 : ℤ)^t)
    (hq : 2 * ((q-a) % (6 * (2 : ℤ)^t)) < (2 : ℤ)^t) :
    p - q ≠ (2 : ℤ)^f - (2 : ℤ)^e := by
  intro heq
  let B := (2 : ℤ)^t
  have hB : 0 < B := by dsimp [B]; positivity
  have h6 : 6 * B ≠ 0 := by omega
  let u := (p-a) % (6*B)
  let v := (q-a) % (6*B)
  let i := (p-a) / (6*B)
  let j := (q-a) / (6*B)
  change 2*u < B at hp
  change 2*v < B at hq
  have hu : 0 ≤ u := Int.emod_nonneg _ h6
  have hv : 0 ≤ v := Int.emod_nonneg _ h6
  have hu' : u + 6*B*i = p-a := Int.emod_add_mul_ediv _ _
  have hv' : v + 6*B*j = q-a := Int.emod_add_mul_ediv _ _
  let T := (2 : ℤ)^(f-t) - 6*(i-j)
  have hpow : (2 : ℤ)^f = B * (2 : ℤ)^(f-t) := by
    dsimp [B]
    rw [← pow_add, Nat.add_sub_of_le (show t ≤ f by omega)]
  have hmain : B*T = (2 : ℤ)^e + u-v := by
    dsimp [T]
    linear_combination hv' - hu' - heq - hpow
  rcases lt_or_eq_of_le (he.trans hh) with hsmall | hsame
  · have h₂ : (2 : ℤ)^e * 2 ≤ B := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (show e+1 ≤ t by omega)
    have hepos : 0 < (2 : ℤ)^e := by positivity
    have hlow : -B < B*T := by omega
    have hhigh : B*T < B := by omega
    have hT : T = 0 := by
      rcases lt_trichotomy T 0 with hn | hz | hp'
      · have hle := mul_le_mul_of_nonneg_left (show T ≤ -1 by omega) hB.le
        omega
      · exact hz
      · have hle := mul_le_mul_of_nonneg_left (show 1 ≤ T by omega) hB.le
        omega
    apply three_not_dvd (f-t)
    refine ⟨2*(i-j), ?_⟩
    dsimp [T] at hT
    omega
  · rw [hsame] at hmain
    change B*T = B+u-v at hmain
    have hlow : 0 < B*T := by omega
    have hhigh : B*T < 2*B := by omega
    have hT : T = 1 := by
      rcases lt_trichotomy T 1 with hn | hz | hp'
      · have hle := mul_le_mul_of_nonneg_left (show T ≤ 0 by omega) hB.le
        omega
      · exact hz
      · have hle := mul_le_mul_of_nonneg_left (show 2 ≤ T by omega) hB.le
        omega
    obtain ⟨w,hw⟩ := dvd_pow_self (2 : ℤ) (show f-t ≠ 0 by omega)
    dsimp [T] at hT
    omega

#print axioms same_block_impossible

end BinaryBand
