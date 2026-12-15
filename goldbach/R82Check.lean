import Mathlib

/- GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
This checks only the finite second-moment and overlap argument. -/
namespace BinaryCuts

open Finset

variable {α : Type*}

noncomputable def live (M : Finset α) (g : α → ℝ) : Finset α :=
  M.filter fun m => g m ≠ 0

def budget (M : Finset α) (K : ℝ) (g : α → ℝ) : Prop :=
  0 < ∑ m ∈ M, g m ∧
  (M.card : ℝ) * (∑ m ∈ M, g m ^ 2) ≤ K * (∑ m ∈ M, g m) ^ 2

theorem live_lower (M : Finset α) {K : ℝ} {g : α → ℝ}
    (hg : budget M K g) :
    (M.card : ℝ) ≤ K * ((live M g).card : ℝ) := by
  have hsum : ∑ m ∈ live M g, g m = ∑ m ∈ M, g m := by
    unfold live
    rw [sum_filter]
    apply sum_congr rfl
    intro m _
    by_cases hm : g m = 0 <;> simp [hm]
  have hsq : ∑ m ∈ live M g, g m ^ 2 = ∑ m ∈ M, g m ^ 2 := by
    unfold live
    rw [sum_filter]
    apply sum_congr rfl
    intro m _
    by_cases hm : g m = 0 <;> simp [hm]
  have hcs := sum_mul_sq_le_sq_mul_sq (live M g) (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hsum, hsq] at hcs
  obtain ⟨hpos, hbound⟩ := hg
  apply le_of_mul_le_mul_right _ (pow_pos hpos 2)
  calc
    _ ≤ (M.card : ℝ) * (((live M g).card : ℝ) * ∑ m ∈ M, g m ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ((live M g).card : ℝ) * ((M.card : ℝ) * ∑ m ∈ M, g m ^ 2) := by ring
    _ ≤ ((live M g).card : ℝ) * (K * (∑ m ∈ M, g m) ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

variable [DecidableEq α]

theorem union_four (M A B C D : Finset α)
    (ha : A ⊆ M) (hb : B ⊆ M) (hc : C ⊆ M) (hd : D ⊆ M) :
    A.card + B.card + C.card + D.card ≤
      M.card + (A ∩ B).card + (A ∩ C).card + (A ∩ D).card +
        (B ∩ C).card + (B ∩ D).card + (C ∩ D).card := by
  have h₁ := card_union_add_card_inter A B
  have h₂ := card_union_add_card_inter (A ∪ B) C
  have h₃ := card_union_add_card_inter (A ∪ B ∪ C) D
  have h₄ := card_union_le (A ∩ C) (B ∩ C)
  have h₅ := card_union_le (A ∩ D) (B ∩ D)
  have h₆ := card_union_le (A ∩ D ∪ B ∩ D) (C ∩ D)
  have h₇ := card_le_card (union_subset (union_subset (union_subset ha hb) hc) hd)
  rw [union_inter_distrib_right] at h₂
  rw [union_inter_distrib_right, union_inter_distrib_right] at h₃
  omega

theorem four_supports (M : Finset α) {K : ℝ} (hK : 0 < K)
    (a b c d : α → ℝ)
    (ha : budget M K a) (hb : budget M K b) (hc : budget M K c) (hd : budget M K d) :
    let A := live M a
    let B := live M b
    let C := live M c
    let D := live M d
    let large := fun S : Finset α => (4-K) * (M.card : ℝ) ≤ 6*K*(S.card : ℝ)
    large (A ∩ B) ∨ large (A ∩ C) ∨ large (A ∩ D) ∨
    large (B ∩ C) ∨ large (B ∩ D) ∨ large (C ∩ D) := by
  intro A B C D large
  have la : (M.card : ℝ) ≤ K * (A.card : ℝ) := live_lower M ha
  have lb : (M.card : ℝ) ≤ K * (B.card : ℝ) := live_lower M hb
  have lc : (M.card : ℝ) ≤ K * (C.card : ℝ) := live_lower M hc
  have ld : (M.card : ℝ) ≤ K * (D.card : ℝ) := live_lower M hd
  have hsum := union_four M A B C D
    (filter_subset _ _) (filter_subset _ _) (filter_subset _ _) (filter_subset _ _)
  have hr : (A.card : ℝ) + B.card + C.card + D.card ≤
      (M.card : ℝ) + (A ∩ B).card + (A ∩ C).card + (A ∩ D).card +
        (B ∩ C).card + (B ∩ D).card + (C ∩ D).card := by exact_mod_cast hsum
  have hp := mul_le_mul_of_nonneg_left hr hK.le
  dsimp only [large]
  by_contra! hn
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hn
  linarith only [la,lb,lc,ld,hp,hab,hac,had,hbc,hbd,hcd]

#print axioms four_supports

end BinaryCuts
