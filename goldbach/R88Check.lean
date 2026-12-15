import Mathlib

/- GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
R88. Finite base expansions, carry bounds, and the two exclusion tests. -/
namespace DigitalShifts

structure Chunk where
  len : ℕ
  bit : ℕ → ℤ
  positive : 0 < len
  bound : ∀ n, 0 ≤ bit n ∧ bit n ≤ 1
  ends : bit (2 ^ len - 1) = bit 0

def phase : List Chunk → ℕ → ℤ
  | [], _ => 0
  | c :: cs, n => c.bit (n % 2 ^ c.len) + phase cs (n / 2 ^ c.len)

theorem carry (cs : List Chunk) (n : ℕ) :
    |phase cs (n + 1) - phase cs n| ≤ 1 := by
  induction cs generalizing n with
  | nil => simp [phase]
  | cons c cs ih =>
    rw [phase, phase]
    let D := (2 : ℕ) ^ c.len
    have hp : 0 < D := by unfold D; positivity
    by_cases h : (n + 1) % D = 0
    · have hm : n % D = D - 1 := by
        have h1 := Nat.mod_add_div n D
        have h2 := Nat.mod_add_div (n+1) D
        rw [Nat.succ_div_of_mod_eq_zero h, Nat.mul_add, Nat.mul_one] at h2
        omega
      have he : c.bit (D - 1) = c.bit 0 := c.ends
      rw [Nat.succ_div_of_mod_eq_zero h, h, hm, he, add_sub_add_left_eq_sub]
      exact ih _
    · rw [Nat.succ_div_of_mod_ne_zero h, add_sub_add_right_eq_sub]
      have h1 := c.bound ((n + 1) % D)
      have h2 := c.bound (n % D)
      change |c.bit ((n + 1) % D) - c.bit (n % D)| ≤ 1
      rw [abs_le]
      omega

theorem onePower (cs : List Chunk) (n e : ℕ) :
    |phase cs (n + 2 ^ e) - phase cs n| ≤ 2 := by
  induction cs generalizing n e with
  | nil => simp [phase]
  | cons c cs ih =>
    rw [phase, phase]
    let D := (2 : ℕ) ^ c.len
    have hp : 0 < D := by unfold D; positivity
    by_cases h : c.len ≤ e
    · have hpw : (2 : ℕ) ^ e = 2 ^ (e - c.len) * D := by
        unfold D
        rw [← pow_add, Nat.sub_add_cancel h]
      rw [hpw, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hp,
        add_sub_add_left_eq_sub]
      exact ih _ _
    · have hstep : (2 : ℕ) ^ e ≤ D :=
        pow_le_pow_right₀ (by norm_num) (show e ≤ c.len by omega)
      have hup : (n + 2 ^ e) / D ≤ (n + D) / D :=
        Nat.div_le_div_right (by omega)
      rw [Nat.add_div_right n hp] at hup
      have hlo : n / D ≤ (n + 2 ^ e) / D := Nat.div_le_div_right (Nat.le_add_right _ _)
      have ht : |phase cs ((n + 2 ^ e) / D) - phase cs (n / D)| ≤ 1 := by
        rcases (show (n + 2 ^ e) / D = n / D ∨ (n + 2 ^ e) / D = n / D + 1 by omega)
          with h0 | h1
        · rw [h0]; simp
        · rw [h1]; exact carry _ _
      have h1 := c.bound ((n + 2 ^ e) % D)
      have h2 := c.bound (n % D)
      change |c.bit ((n + 2 ^ e) % D) + phase cs ((n + 2 ^ e) / D) -
        (c.bit (n % D) + phase cs (n / D))| ≤ 2
      rw [abs_le] at ht ⊢
      omega

theorem meeting (cs : List Chunk) (a : ℤ) (p q e f : ℕ)
    (h : p + 2 ^ e = q + 2 ^ f) :
    |(a + phase cs p) - (a + phase cs q)| ≤ 4 := by
  have hp := onePower cs p e
  have hq := onePower cs q f
  rw [h] at hp
  rw [abs_le] at hp hq ⊢
  omega

theorem boundary (u v : ℤ) (hu : u % 40 < 16)
    (hv : 20 ≤ v % 40) (hv' : v % 40 < 36) : ¬ |u - v| ≤ 4 := by
  rw [abs_le]
  omega

private theorem three_not_dvd (n : ℕ) : ¬ (3 : ℤ) ∣ (2 : ℤ) ^ n := by
  intro h
  have hp : Prime (3 : ℤ) := by norm_num
  have h' := hp.dvd_of_dvd_pow h
  norm_num at h'

theorem separated (t h e f : ℕ)
    (hh : h ≤ t) (ht : t ≤ h + 1) (he : e ≤ h) (hf : h < f) (z : ℤ) :
    (2 : ℤ) ^ t ≤ 2 * |(2 : ℤ)^f - 2^e - 6 * (2 : ℤ)^t * z| := by
  let B := (2 : ℤ)^t
  have hB : 0 < B := by dsimp [B]; positivity
  let T := (2 : ℤ)^(f-t) - 6*z
  have hmain : (2 : ℤ)^f - 2^e - 6*B*z = B*T - 2^e := by
    have hpow : (2 : ℤ)^f = B * (2 : ℤ)^(f-t) := by
      dsimp [B]
      rw [← pow_add, Nat.add_sub_of_le (show t ≤ f by omega)]
    rw [hpow]
    dsimp [T]
    ring
  rw [hmain]
  have hleft := le_abs_self (B*T - (2:ℤ)^e)
  have hright := neg_le_abs (B*T - (2:ℤ)^e)
  have ht0 : T ≠ 0 := by
    intro h0
    apply three_not_dvd (f-t)
    refine ⟨2*z, ?_⟩
    dsimp [T] at h0
    omega
  rcases lt_or_eq_of_le (he.trans hh) with hsmall | hsame
  · have h₂ : (2 : ℤ)^e * 2 ≤ B := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (show e+1 ≤ t by omega)
    have hpos : 0 < (2 : ℤ)^e := by positivity
    rcases lt_or_gt_of_ne ht0 with hn | hp
    · have hl := mul_le_mul_of_nonneg_left (show T ≤ -1 by omega) hB.le
      omega
    · have hl := mul_le_mul_of_nonneg_left (show 1 ≤ T by omega) hB.le
      omega
  · rw [hsame] at hleft hright ⊢
    have ht1 : T ≠ 1 := by
      obtain ⟨w,hw⟩ := dvd_pow_self (2 : ℤ) (show f-t ≠ 0 by omega)
      dsimp [T]
      omega
    rcases lt_or_gt_of_ne ht1 with hn | hp
    · have hl := mul_le_mul_of_nonneg_left (show T ≤ 0 by omega) hB.le
      omega
    · have hl := mul_le_mul_of_nonneg_left (show 2 ≤ T by omega) hB.le
      omega

theorem inside (p q a b : ℤ) (t h e f : ℕ)
    (hh : h ≤ t) (ht : t ≤ h + 1) (he : e ≤ h) (hf : h < f)
    (hab : |a - b| ≤ 4)
    (hp : (20*p - 2^t*a) % (120*(2:ℤ)^t) < 6*(2:ℤ)^t)
    (hq : (20*q - 2^t*b) % (120*(2:ℤ)^t) < 6*(2:ℤ)^t) :
    p - q ≠ (2:ℤ)^f - 2^e := by
  intro heq
  let B := (2:ℤ)^t
  have hB : 0 < B := by dsimp [B]; positivity
  have hn : 120 * B ≠ 0 := by omega
  let u := (20*p-B*a) % (120*B)
  let v := (20*q-B*b) % (120*B)
  let i := (20*p-B*a) / (120*B)
  let j := (20*q-B*b) / (120*B)
  change u < 6*B at hp
  change v < 6*B at hq
  have hu : 0 ≤ u := Int.emod_nonneg _ hn
  have hv : 0 ≤ v := Int.emod_nonneg _ hn
  have hu' : u + 120*B*i = 20*p-B*a := Int.emod_add_mul_ediv _ _
  have hv' : v + 120*B*j = 20*q-B*b := Int.emod_add_mul_ediv _ _
  have hmain : 20*(p-q-6*B*(i-j)) = u-v + B*(a-b) := by
    linear_combination hv' - hu'
  rw [abs_le] at hab
  have hl := mul_le_mul_of_nonneg_left (show -4 ≤ a-b by omega) hB.le
  have hr := mul_le_mul_of_nonneg_left (show a-b ≤ 4 by omega) hB.le
  have hd := separated t h e f hh ht he hf (i-j)
  rw [← heq] at hd
  change B ≤ 2 * |p-q-6*B*(i-j)| at hd
  rw [abs_eq_max_neg] at hd
  omega

#print axioms carry
#print axioms onePower
#print axioms meeting
#print axioms boundary
#print axioms separated
#print axioms inside

end DigitalShifts
