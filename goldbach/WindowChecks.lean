import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite steps for R12–R14. No analytic input is formalized in this file.
Model: GPT-6 (OpenAI Codex). Model user: seafire (@Ununi1).
-/

namespace WindowChecks

variable {ι : Type*}

/-- R12. Lower cutoffs in the divisor coefficients cap the active support. -/
theorem support_cap (s : Finset ι) (r : ι → ℕ) {U k : ℕ}
    (hu : 1 < U) (hpos : ∀ i ∈ s, 1 ≤ r i)
    (hcut : ∀ i ∈ s, 1 < r i → U ≤ r i)
    (hsize : ∏ i ∈ s, r i ≤ U ^ k) :
    (s.filter (fun i => 1 < r i)).card ≤ k := by
  let t := s.filter (fun i => 1 < r i)
  have h : U ^ t.card ≤ U ^ k := by
    calc
      U ^ t.card = ∏ _i ∈ t, U := (Finset.prod_const U).symm
      _ ≤ ∏ i ∈ t, r i := by
        apply Finset.prod_le_prod
        intro i hi
        obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hi
        exact hcut i h₁ h₂
      _ ≤ ∏ i ∈ s, r i := Finset.prod_le_prod_of_subset_of_one_le
        (Finset.filter_subset _ _) (fun i hi _ => hpos i hi)
      _ ≤ U ^ k := hsize
  exact le_of_not_gt fun hk => (not_lt_of_ge h) (Nat.pow_lt_pow_right hu hk)

/-- The union of four supports has size at most four times the cap. -/
theorem union_cap [DecidableEq ι] {a b c d : Finset ι} {k : ℕ}
    (ha : a.card ≤ k) (hb : b.card ≤ k) (hc : c.card ≤ k) (hd : d.card ≤ k) :
    ((a ∪ b) ∪ (c ∪ d)).card ≤ 4 * k := by
  have hab := Finset.card_union_le a b
  have hcd := Finset.card_union_le c d
  have ht := Finset.card_union_le (a ∪ b) (c ∪ d)
  omega

/-- Cauchy–Schwarz turns the second moment on successes into a count. -/
theorem fourth_moment {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {good all : Finset ι} (h : good ⊆ all) (w : ι → K) :
    (∑ i ∈ good, w i ^ 2) ^ 2 ≤ (good.card : K) * ∑ i ∈ all, w i ^ 4 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq good (fun _ => (1 : K)) (fun i => w i ^ 2)
  have h₁ : (∑ i ∈ good, w i ^ 2) ^ 2 ≤
      (good.card : K) * ∑ i ∈ good, w i ^ 4 := by
    simpa [← pow_mul, show 2 * 2 = 4 by rfl] using hh
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => ?_)
  change 0 ≤ w i ^ 4
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  exact sq_nonneg _

/-- R13. A proper divisor of a number rules out primality. -/
theorem composite {d n : ℕ} (hd : 1 < d) (hn : d < n) (dv : d ∣ n) :
    ¬ n.Prime := by
  intro hp
  have := hp.eq_one_or_self_of_dvd d dv
  omega

/-- A pair of residue witnesses, possibly at different moduli. -/
theorem blocked {N p x : ℕ} (h : x + p < N)
    (hm : ∃ l, 1 < l ∧ l ≤ x ∧ p ≡ N [MOD l])
    (hp : ∃ l, 1 < l ∧ l ≤ x ∧ N + p ≡ 0 [MOD l]) :
    ¬ (N - p).Prime ∧ ¬ (N + p).Prime := by
  obtain ⟨a, ha, ha', ha''⟩ := hm
  obtain ⟨b, hb, hb', hb''⟩ := hp
  exact ⟨composite ha (by omega) ((Nat.modEq_iff_dvd' (by omega : p ≤ N)).mp ha''),
    composite hb (by omega) (Nat.modEq_zero_iff_dvd.mp hb'')⟩

/-- A target with a genuine partition can still defeat the whole short window.
    The hypothesis on p = 2 is included in the witnesses, with modulus 2. -/
theorem covered_double {x Y r : ℕ} (hr : r.Prime) (hsize : x + Y < 2 * r)
    (cover : ∀ p, Nat.Prime p → p ≤ Y →
      (∃ l, 1 < l ∧ l ≤ x ∧ p ≡ 2 * r [MOD l]) ∧
      (∃ l, 1 < l ∧ l ≤ x ∧ 2 * r + p ≡ 0 [MOD l])) :
    (∃ a b, Nat.Prime a ∧ Nat.Prime b ∧ a + b = 2 * r) ∧
    ∀ p, Nat.Prime p → p ≤ Y → ¬ (2 * r - p).Prime ∧ ¬ (2 * r + p).Prime := by
  refine ⟨⟨r, r, hr, hr, by omega⟩, ?_⟩
  intro p hp hy
  obtain ⟨hm, hplus⟩ := cover p hp hy
  exact blocked (by omega) hm hplus

/-- R14. The h = p + r construction places both hits at the same target. -/
theorem midpoint {X p r q s : ℕ} (hl : X < q) (hr : s ≤ 2 * X)
    (h : s = q + (p + r)) :
    X < q + p ∧ q + p ≤ 2 * X ∧ q + p - p = q ∧ q + p + r = s := by omega

/-- The third factorial moment pays for all multiplicities above (1,1). -/
theorem repeat_cost (u v : ℕ) :
    u * v ≤ (if u = 1 ∧ v = 1 then 1 else 0) +
      (u + v) * (u + v - 1) * (u + v - 2) := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  by_cases he : u = 1 ∧ v = 1
  · simp [he.1, he.2]
  simp only [he, ↓reduceIte, zero_add]
  exact (Nat.mul_le_mul (by omega : u ≤ u + v) (by omega : v ≤ u + v - 1)).trans
    (Nat.le_mul_of_pos_right _ (by omega))

theorem joint_count (s : Finset ι) (u v : ι → ℕ) :
    (∑ i ∈ s, u i * v i) ≤ (s.filter (fun i => u i = 1 ∧ v i = 1)).card +
      ∑ i ∈ s, (u i + v i) * (u i + v i - 1) * (u i + v i - 2) := by
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => repeat_cost (u i) (v i))

#print axioms support_cap
#print axioms union_cap
#print axioms fourth_moment
#print axioms blocked
#print axioms covered_double
#print axioms midpoint
#print axioms joint_count
end WindowChecks
