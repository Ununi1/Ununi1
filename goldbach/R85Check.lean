import Mathlib

/- GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
Finite selection steps in R85 for seafire's two-sided shifts.
The analytic inputs and counting of congruence classes are not formalized here. -/

namespace SharedShifts

open Finset
open scoped Classical

variable {α β : Type*}

/-- A dense relation has many rows of moderately large degree. -/
theorem retainRows (P : Finset α) (D : Finset β) (hD : D.Nonempty)
    (d : α → ℝ) (hd : ∀ a ∈ P, d a ≤ D.card)
    (u : ℝ) (hu : 0 ≤ u)
    (hs : 2 * u * P.card * D.card ≤ ∑ a ∈ P, d a) :
    u * P.card ≤ ((P.filter fun a => u * D.card ≤ d a).card : ℝ) := by
  have h : ∑ a ∈ P, d a ≤ ∑ a ∈ P,
      (u * (D.card : ℝ) + (if u * D.card ≤ d a then (1 : ℝ) else 0) * D.card) := by
    apply sum_le_sum
    intro a ha
    split
    · have := hd a ha
      linarith [show 0 ≤ u * (D.card : ℝ) by positivity]
    · linarith
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, sum_boole] at h
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < D.card by exact_mod_cast card_pos.mpr hD)
  linarith

/-- One admissible column retains at least a fraction t of the current rows. -/
theorem oneColumn (A : Finset α) (D : Finset β) (hD : D.Nonempty)
    (E : α → β → Prop) (t : ℝ)
    (h : ∀ a ∈ A, t * D.card ≤ ((D.filter (E a)).card : ℝ)) :
    ∃ b ∈ D, t * A.card ≤ ((A.filter fun a => E a b).card : ℝ) := by
  have havg : ∑ _b ∈ D, t * A.card ≤
      ∑ b ∈ D, ((A.filter fun a => E a b).card : ℝ) := by
    calc
      _ = ∑ _a ∈ A, t * D.card := by simp only [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ A, ((D.filter (E a)).card : ℝ) := sum_le_sum h
      _ = _ := by
        simp only [← sum_boole]
        rw [sum_comm]
  exact exists_le_of_sum_le hD havg

/-- The admissibility predicate can impose restrictions on the entire list of
columns, e.g. avoiding repeated absolute values in either of two windows. -/
theorem chooseColumns (P : Finset α) (hP : P.Nonempty)
    (D : Finset β) (hD : D.Nonempty) (E : α → β → Prop)
    (ok : Finset β → Prop) (h0 : ok ∅) (k : ℕ) (t : ℝ) (ht : 0 < t)
    (h : ∀ T ⊆ D, ok T → T.card < k → ∀ a ∈ P,
      t * D.card ≤ ((D.filter fun b => b ∉ T ∧ ok (insert b T) ∧ E a b).card : ℝ)) :
    ∃ T ⊆ D, ok T ∧ T.card = k ∧ ∃ A ⊆ P, t ^ k * P.card ≤ (A.card : ℝ) ∧
      ∀ a ∈ A, ∀ b ∈ T, E a b := by
  suffices H : ∀ n ≤ k, ∃ T ⊆ D, ok T ∧ T.card = n ∧ ∃ A ⊆ P,
      t ^ n * P.card ≤ (A.card : ℝ) ∧ ∀ a ∈ A, ∀ b ∈ T, E a b from H k le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨∅, empty_subset D, h0, card_empty, P, Subset.rfl, by simp, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨T, hTD, hok, hT, A, hAP, hA, hE⟩ := ih (by omega)
    obtain ⟨b, hb, hB⟩ := oneColumn A D hD
      (fun a b => b ∉ T ∧ ok (insert b T) ∧ E a b) t
      (fun a ha => by
        convert h T hTD hok (by omega) a (hAP ha) using 1
        congr 4)
    let B := A.filter fun a => b ∉ T ∧ ok (insert b T) ∧ E a b
    have hm : t ^ (n + 1) * P.card ≤ (B.card : ℝ) := by
      rw [pow_succ', mul_assoc]
      convert (mul_le_mul_of_nonneg_left hA ht.le).trans hB using 1
      unfold B
      congr 4
    have hp : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr hP
    have hpos : 0 < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hm
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < B.card by exact_mod_cast hpos)
    obtain ⟨_, hnew, hok', _⟩ := mem_filter.mp ha
    refine ⟨insert b T, insert_subset hb hTD, hok', by rw [card_insert_of_notMem hnew, hT],
      B, (filter_subset _ _).trans hAP, hm, ?_⟩
    intro x hx y hy
    obtain ⟨hxa, _, _, hxb⟩ := mem_filter.mp hx
    rcases mem_insert.mp hy with rfl | hy
    · exact hxb
    · exact hE x hxa y hy

/-- Greedy row selection when each selected row excludes at most M rows.
Self-exclusion is included in the budget. -/
theorem chooseRows (P : Finset α) (ok : Finset α → Prop) (h0 : ok ∅)
    (s M : ℕ) (hP : s * M < P.card)
    (h : ∀ A ⊆ P, ok A → A.card < s →
      (P.filter fun a => ¬ (a ∉ A ∧ ok (insert a A))).card ≤ A.card * M) :
    ∃ A ⊆ P, ok A ∧ A.card = s := by
  suffices H : ∀ n ≤ s, ∃ A ⊆ P, ok A ∧ A.card = n from H s le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨∅, empty_subset P, h0, card_empty⟩
  | succ n ih =>
    intro hn
    obtain ⟨A, hAP, hok, hA⟩ := ih (by omega)
    have hbad := h A hAP hok (by omega)
    have hpart := card_filter_add_card_filter_not (s := P) (fun a => a ∉ A ∧ ok (insert a A))
    have hmul : A.card * M ≤ s * M := Nat.mul_le_mul_right M (by omega)
    have hgood : 0 < (P.filter fun a => a ∉ A ∧ ok (insert a A)).card := by omega
    obtain ⟨a, ha⟩ := card_pos.mp hgood
    obtain ⟨hap, hnew, hnext⟩ := mem_filter.mp ha
    exact ⟨insert a A, insert_subset hap hAP, hnext, by rw [card_insert_of_notMem hnew, hA]⟩

#print axioms retainRows
#print axioms oneColumn
#print axioms chooseColumns
#print axioms chooseRows

end SharedShifts
