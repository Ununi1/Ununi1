import Mathlib

/- GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
Finite checks for the cross-row extension of seafire's two-sided shifts.
No analytic input, including the prime estimate, is formalized here. -/

namespace Cross100
open Finset

/-- For fixed correction, target, and donor (r, d), at most one
    admissible step and one receiving large factor are possible. -/
theorem donor_unique {r d k l x y t u : ℤ}
    (hr : 0 < r) (hd : IsCoprime r (5*d))
    (hk : 0 < k ∧ k < r) (hl : 0 < l ∧ l < r)
    (h : r*x = t + u + 5*k*d) (g : r*y = t + u + 5*l*d) :
    k = l ∧ x = y := by
  have a : r ∣ k-l := by
    apply hd.dvd_of_dvd_mul_right
    refine ⟨x-y, ?_⟩
    linear_combination g - h
  have e : k = l := by
    obtain ⟨m, hm⟩ := a
    rcases lt_trichotomy m 0 with hm'|hm'|hm'
    · have z : r*m ≤ r*(-1) := mul_le_mul_of_nonneg_left (by omega) hr.le
      omega
    · subst m; omega
    · have z : r*1 ≤ r*m := mul_le_mul_of_nonneg_left (by omega) hr.le
      omega
  subst l
  exact ⟨rfl, mul_left_cancel₀ hr.ne' (h.trans g.symm)⟩

/-- Rows are ((r, sⱼ), (k, sᵢ)). The donor projection is injective. -/
theorem donor_cap (C : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (D : Finset (ℤ × ℤ))
    (t u e : ℤ)
    (rows : ∀ z ∈ C, z.1 ∈ D ∧ 0 < z.1.1 ∧
      IsCoprime z.1.1 (5*(z.1.2+e*z.1.1)) ∧
      (0 < z.2.1 ∧ z.2.1 < z.1.1) ∧
      z.1.1*z.2.2 = t + u + 5*z.2.1*(z.1.2+e*z.1.1)) :
    C.card ≤ D.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · exact fun z hz => (rows z hz).1
  · rintro ⟨d,k,x⟩ hx ⟨a,l,y⟩ hy eq
    change d = a at eq
    subst a
    obtain ⟨_, hr, hd, hk, h⟩ := rows (d,k,x) hx
    obtain ⟨_, _, _, hl, g⟩ := rows (d,l,y) hy
    obtain ⟨hkl, hxy⟩ := donor_unique hr hd hk hl h g
    change k = l at hkl
    change x = y at hxy
    rw [hkl, hxy]

theorem factor_relations {r s z e k t u : ℤ}
    (h : r*s = t+u+5*k*(z+e*r)) :
    r ∣ t+u+5*k*z ∧ k ∣ r*s-t-u := by
  constructor
  · refine ⟨s-5*k*e, ?_⟩
    linear_combination -h
  · refine ⟨5*(z+e*r), ?_⟩
    linear_combination h

theorem opposite {N q t D p : ℤ} (h : q = N-p) (g : t = q-D) :
    N-t = p+D := by omega

theorem scale {Y Z : ℝ} (lo : 0.034 < Y) (hi : Y < 0.213)
    (low : 2.67 < Z) (high : Z < 2.73) :
    0.012 < Y/Z ∧ Y/Z < 0.080 := by
  have hz : 0 < Z := by linarith
  rw [lt_div_iff₀ hz, div_lt_iff₀ hz]
  constructor <;> linarith

theorem window {N W q u₀ t k d : ℝ} (hn : 0 < N)
    (h : |(q-t-u₀-W/2)/N - 5*k*d/N| < 2*(W/(4*N))) :
    u₀ < q-t-5*k*d ∧ q-t-5*k*d < u₀+W := by
  rw [← sub_div, abs_div, abs_of_pos hn] at h
  have e : |q-t-u₀-W/2-5*k*d| < W/2 := by
    have a := (div_lt_iff₀ hn).mp h
    rw [show 2*(W/(4*N))*N = W/2 by field_simp; ring] at a
    exact a
  rw [abs_lt] at e
  constructor <;> linarith

theorem second_moment {α : Type*} (U : Finset α) (m : α → ℝ) :
    (∑ u ∈ U, m u)^2 ≤ (U.card : ℝ) * ∑ u ∈ U, (m u)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) m

theorem weighted {α β : Type*} (U : Finset α) (T : Finset β) (m : α → β → ℝ)
    (w : β → ℝ) (c : ℝ) (hw : ∀ t ∈ T, 0 ≤ w t)
    (hm : ∀ t ∈ T, c ≤ ∑ u ∈ U, m u t) :
    c * ∑ t ∈ T, w t ≤ ∑ u ∈ U, ∑ t ∈ T, w t * m u t := by
  rw [mul_sum, sum_comm (s := U) (t := T)]
  refine sum_le_sum fun t ht => ?_
  rw [← mul_sum, mul_comm c]
  exact mul_le_mul_of_nonneg_left (hm t ht) (hw t ht)

/-- All targets from a common correction and sign have the same residue. -/
theorem residue {r s e d k t u : ℤ}
    (hr : 3 ∣ r^2-1) (hs : 3 ∣ s+e*r) (hd : 3 ∣ d)
    (h : r*s = t + u + 5*k*d) : 3 ∣ t+u+e := by
  have a : (3:ℤ) ∣ r*(s+e*r)-e*(r^2-1)-5*k*d :=
    dvd_sub (dvd_sub (hs.mul_left r) (hr.mul_left e)) (hd.mul_left (5*k))
  convert a using 1
  linear_combination -h

theorem unique_class {t t' e u : ℤ} (h : 3 ∣ t+u+e) (g : 3 ∣ t'+u+e) :
    3 ∣ t-t' := by
  convert dvd_sub h g using 1
  ring

theorem two_classes : ∀ u e : ℤ, ¬ (3 ∣ 2492587+u+e ∧ 3 ∣ 2492729+u+e) := by
  rintro u e ⟨h,g⟩
  have a := unique_class h g
  norm_num at a

theorem two_pairs :
    Nat.Prime 2492587 ∧ Nat.Prime 4984883 ∧ Nat.Prime 2492729 ∧ Nat.Prime 4984741 ∧
    2492587+4984883 = (7477470 : ℕ) ∧ 2492729+4984741 = (7477470 : ℕ) ∧
    (7477470 : ℕ) < 3*2492587 ∧ (2492587 : ℕ) < 2492729 ∧
    2*2492729 < (7477470 : ℕ) := by norm_num

#print axioms residue
#print axioms unique_class
#print axioms two_classes
#print axioms two_pairs

#print axioms donor_unique
#print axioms donor_cap
#print axioms factor_relations
#print axioms opposite
#print axioms scale
#print axioms window
#print axioms second_moment
#print axioms weighted
end Cross100
