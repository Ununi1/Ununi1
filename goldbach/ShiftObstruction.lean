import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

/-!
Finite implications for the square shifts in R28.
The overlap estimate and the two positivity conditions are hypotheses.
No estimate for large even N or for the platform's particular range is asserted.

Model: GPT-6 (OpenAI Codex). Model user: seafire (@Ununi1).
-/
namespace ShiftObstruction

open Finset

def mid (N k : ℕ) : Finset ℕ :=
  (range N).filter fun a =>
    N ≤ 3 * a ∧ 3 * a ≤ 2 * N ∧
    32 * k ^ 2 + 2 ≤ a ∧ a + 18 * k ^ 2 + 2 ≤ N ∧
    (a - 32 * k ^ 2).Prime ∧ (N - a - 18 * k ^ 2).Prime

def left (N k : ℕ) := (mid N k).filter Nat.Prime
def right (N k : ℕ) := (mid N k).filter fun a => (N - a).Prime

def central (N : ℕ) : Finset ℕ :=
  (range N).filter fun a =>
    N ≤ 3 * a ∧ 3 * a ≤ 2 * N ∧ a.Prime ∧ (N - a).Prime

def Overlap (N : ℕ) (K : Finset ℕ) : Prop :=
  (∑ k ∈ K, (left N k).card * (right N k).card) ≤
    4 * ∑ k ∈ K, (mid N k).card * (left N k ∩ right N k).card

def cost (N : ℕ) (K S : Finset ℕ) :=
  (∑ k ∈ S, (left N k).card) + ∑ k ∈ K \ S, (right N k).card

def smaller (N k : ℕ) := min (left N k).card (right N k).card
def selector (N : ℕ) (K : Finset ℕ) :=
  K.filter fun k => (left N k).card ≤ (right N k).card

variable {N : ℕ} {K S : Finset ℕ}

theorem cost_lower (N : ℕ) (hs : S ⊆ K) :
    ∑ k ∈ K, smaller N k ≤ cost N K S := by
  rw [← sum_sdiff hs, add_comm]
  exact Nat.add_le_add (sum_le_sum fun _ _ => min_le_left _ _)
    (sum_le_sum fun _ _ => min_le_right _ _)

theorem selector_cost (N : ℕ) (K : Finset ℕ) :
    cost N K (selector N K) = ∑ k ∈ K, smaller N k := by
  have hs : selector N K ⊆ K := filter_subset _ _
  rw [← sum_sdiff hs, add_comm]
  refine congrArg₂ Nat.add (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro k hk
    exact (min_eq_left (mem_filter.mp hk).2).symm
  · intro k hk
    obtain ⟨hK, hS⟩ := mem_sdiff.mp hk
    exact (min_eq_right (le_of_not_ge fun h => hS (mem_filter.mpr ⟨hK, h⟩))).symm

theorem positive_iff (N : ℕ) (K : Finset ℕ) :
    (∀ S ⊆ K, 0 < cost N K S) ↔
      ∃ k ∈ K, 0 < (left N k).card ∧ 0 < (right N k).card := by
  constructor
  · intro h
    have hp := h (selector N K) (filter_subset _ _)
    rw [selector_cost] at hp
    obtain ⟨k, hk, hk'⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    exact ⟨k, hk, lt_min_iff.mp (Nat.pos_of_ne_zero hk')⟩
  · rintro ⟨k, hk, hl, hr⟩ S hs
    have h : smaller N k ≤ ∑ j ∈ K, smaller N j :=
      single_le_sum (fun _ _ => Nat.zero_le _) hk
    exact (lt_min hl hr).trans_le (h.trans (cost_lower N hs))

theorem intersection_subset (N k : ℕ) :
    left N k ∩ right N k ⊆ central N := by
  intro a ha
  obtain ⟨hl, hr⟩ := mem_inter.mp ha
  obtain ⟨hm, hp⟩ := mem_filter.mp hl
  obtain ⟨haN, h₁, h₂, _⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨haN, h₁, h₂, hp, (mem_filter.mp hr).2⟩

/-- Quantitative bound before any analytic input other than overlap. -/
theorem square_bound (ho : Overlap N K) :
    (cost N K (selector N K)) ^ 2 ≤
      K.card * (4 * ((∑ k ∈ K, (mid N k).card) * (central N).card)) := by
  rw [selector_cost]
  have hsq : (∑ k ∈ K, smaller N k) ^ 2 ≤
      K.card * ∑ k ∈ K, smaller N k ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq K (fun _ => (1 : ℕ)) (smaller N)
  refine hsq.trans (Nat.mul_le_mul_left _ ?_)
  have h : (∑ k ∈ K, smaller N k ^ 2) ≤
      ∑ k ∈ K, (left N k).card * (right N k).card := by
    refine sum_le_sum fun k _ => ?_
    rw [sq]
    exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
  rw [sum_mul]
  exact (h.trans ho).trans (Nat.mul_le_mul_left _
    (sum_le_sum fun k _ => Nat.mul_le_mul_left _ (card_le_card (intersection_subset N k))))

/-- A single target with no central split forces a zero-cost choice of sides. -/
theorem obstruction (ho : Overlap N K) (hn : ¬ (central N).Nonempty) :
    ∃ S ⊆ K, cost N K S = 0 := by
  refine ⟨selector N K, filter_subset _ _, ?_⟩
  have h := square_bound ho
  simpa [not_nonempty_iff_eq_empty.mp hn] using h

theorem empty_side (ho : Overlap N K) (hn : ¬ (central N).Nonempty) {k : ℕ} (hk : k ∈ K) :
    left N k = ∅ ∨ right N k = ∅ := by
  obtain ⟨S, hs, he⟩ := obstruction ho hn
  by_cases hl : (left N k).Nonempty
  · refine Or.inr (not_nonempty_iff_eq_empty.mp fun hr => ?_)
    have h := (positive_iff N K).mpr ⟨k, hk, card_pos.mpr hl, card_pos.mpr hr⟩
    exact (h S hs).ne' he
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hl)

theorem central_of_all_choices (ho : Overlap N K) (h : ∀ S ⊆ K, 0 < cost N K S) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N ∧ N ≤ 3 * p ∧ 3 * p ≤ 2 * N := by
  have hc : (central N).Nonempty := by
    by_contra hn
    obtain ⟨S, hs, he⟩ := obstruction ho hn
    exact (h S hs).ne' he
  obtain ⟨p, hp⟩ := hc
  obtain ⟨hpN, h₁, h₂, hp', hq⟩ := mem_filter.mp hp
  exact ⟨p, N - p, hp', hq, Nat.add_sub_of_le (mem_range.mp hpN).le, h₁, h₂⟩

theorem central_of_shared_step (ho : Overlap N K)
    (h : ∃ k ∈ K, 0 < (left N k).card ∧ 0 < (right N k).card) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N ∧ N ≤ 3 * p ∧ 3 * p ≤ 2 * N :=
  central_of_all_choices ho ((positive_iff N K).mpr h)

#print axioms cost_lower
#print axioms selector_cost
#print axioms positive_iff
#print axioms intersection_subset
#print axioms square_bound
#print axioms obstruction
#print axioms empty_side
#print axioms central_of_all_choices
#print axioms central_of_shared_step

end ShiftObstruction