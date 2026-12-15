import Mathlib

/- GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
Finite selection and identities in R91 and R95 for seafire's two-sided shifts.
The density and analytic estimates are hypotheses, not formalized here.
The one-column averaging step is from R85Check. -/

namespace ShiftGrid91

open Finset
open scoped Classical

variable {α β : Type*}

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



/-- The admissible extensions depend on the row and on all earlier columns. -/
theorem dynamicColumns (P : Finset α) (hP : P.Nonempty)
    (D : Finset β) (hD : D.Nonempty)
    (ok : α → Finset β → Prop) (h0 : ∀ a ∈ P, ok a ∅)
    (k : ℕ) (t : ℝ) (ht : 0 < t)
    (h : ∀ T ⊆ D, T.card < k → ∀ a ∈ P, ok a T →
       t * D.card ≤ ((D.filter fun b => b ∉ T ∧ ok a (insert b T)).card : ℝ)) :
    ∃ T ⊆ D, T.card = k ∧ ∃ A ⊆ P, t ^ k * P.card ≤ (A.card : ℝ) ∧
      ∀ a ∈ A, ok a T := by
  suffices H : ∀ n ≤ k, ∃ T ⊆ D, T.card = n ∧ ∃ A ⊆ P,
      t ^ n * P.card ≤ (A.card : ℝ) ∧ ∀ a ∈ A, ok a T from H k le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨∅, empty_subset D, card_empty, P, Subset.rfl, by simp, h0⟩
  | succ n ih =>
    intro hn
    obtain ⟨T, hTD, hT, A, hAP, hA, hE⟩ := ih (by omega)
    obtain ⟨b, hb, hB⟩ := oneColumn A D hD
      (fun a b => b ∉ T ∧ ok a (insert b T)) t
      (fun a ha => by
        convert h T hTD (by omega) a (hAP ha) (hE a ha) using 1
        congr 4)
    let C := A.filter fun a => b ∉ T ∧ ok a (insert b T)
    have hm : t ^ (n + 1) * P.card ≤ (C.card : ℝ) := by
      rw [pow_succ', mul_assoc]
      convert (mul_le_mul_of_nonneg_left hA ht.le).trans hB using 1
      unfold C
      congr 4
    have hp : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr hP
    have hpos : 0 < (C.card : ℝ) := lt_of_lt_of_le (by positivity) hm
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < C.card by exact_mod_cast hpos)
    have hnew := (mem_filter.mp ha).2.1
    refine ⟨insert b T, insert_subset hb hTD, by rw [card_insert_of_notMem hnew, hT],
      C, (filter_subset _ _).trans hAP, hm, ?_⟩
    exact fun x hx => (mem_filter.mp hx).2.2

/-- The exceptional rows are charged to disjoint bad-window sets. -/
theorem chargeBad (A : Finset α) (bad : Finset β) (slots : α → Finset β)
    (hsub : ∀ a ∈ A, slots a ⊆ bad)
    (hdis : Set.PairwiseDisjoint (↑A : Set α) slots)
    (U K : ℕ) (h : ∀ a ∈ A, U * K ≤ (slots a).card) :
    A.card * (U * K) ≤ bad.card := by
  have hs : A.biUnion slots ⊆ bad := by
    intro b hb
    obtain ⟨a, ha, hx⟩ := mem_biUnion.mp hb
    exact hsub a ha hx
  have hm := card_le_card hs
  rw [card_biUnion hdis] at hm
  simpa using (sum_le_sum h).trans hm

theorem factors (r s k ε u : ℤ) :
    r*s + (5*k*(s+ε*r)+u) + ε*(5*k)^2 - u = (r+5*k)*(s+5*ε*k) ∧
    r*s - (5*k*(s+ε*r)+u) + ε*(5*k)^2 + u = (r-5*k)*(s-5*ε*k) := by
  constructor <;> ring

theorem budget :
    (1 : ℚ)/4 + 3/2 * 0.500008 > 1 + (21/2)/1000000 ∧
    (0.99 : ℚ) - 3/2 * 0.05 + 0.50001/2 > 1 + (21/2)/70 ∧
    (0.99 : ℚ) - 8/11 + 3/2 * 0.64 > 1 + (21/2)/70 ∧
    (1 : ℚ) - 1/70 + 0.012 < 0.998 ∧
    (1 : ℚ) - 0.167 + 0.165 < 0.9985 := by norm_num

#print axioms oneColumn
#print axioms dynamicColumns
#print axioms chargeBad
#print axioms factors
#print axioms budget

end ShiftGrid91
