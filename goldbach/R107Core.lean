import Mathlib

/- GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
Finite parts of the argument for the original two-sided offset. -/
namespace Offset107
open Finset

theorem row_error (p d : ℝ) (h : p ≠ d) :
    p * ((p-d)-d) / (p-d)^2 - 1 = -d^2/(p-d)^2 := by
  have hd : p-d ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

theorem average_keep {ι : Type*} (s : Finset ι) (g : ι → ℝ) (E c : ℝ)
    (hc : 0 ≤ c) (hg : s.card * c ≤ ∑ i ∈ s, g i)
    (_he : 0 ≤ E) :
    (s.card:ℝ) * c^2 - E * (∑ i ∈ s, (g i)^2) ≤
      ∑ i ∈ s, ((g i)^2 - E * (g i)^2) := by
  have H := Finset.sum_nonneg (s:=s) (f:=fun i => (g i-c)^2) (fun i _ => sq_nonneg _)
  simp only [sub_sq, Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul] at H ⊢
  nlinarith only [H,mul_le_mul_of_nonneg_left hg hc]

theorem heavy_loss {ι : Type*} (s : Finset ι) (d : ι → ℕ) (K : ℕ) :
    K * (∑ x ∈ s.filter (fun x => K < d x), d x) ≤ ∑ x ∈ s, d x ^ 2 := by
  rw [Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
    (fun x => K < d x) s) (fun _ _ _ => Nat.zero_le _))
  apply Finset.sum_le_sum
  intro x hx
  rw [sq]
  exact Nat.mul_le_mul_right _ (Finset.mem_filter.mp hx).2.le

theorem greedy {ι : Type*} (bad : ι → ι → Prop) [DecidableRel bad]
    (sym : ∀ i j, bad i j → bad j i) (self : ∀ i, bad i i)
    (s : Finset ι) (K : ℕ)
    (hd : ∀ i ∈ s, (s.filter (bad i)).card ≤ K) :
    ∃ t : Finset ι, t ⊆ s ∧ s.card ≤ K*t.card ∧
      ∀ i ∈ t, ∀ j ∈ t, bad i j → i = j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨i,hi⟩ := h
      let r := s.filter (fun j => ¬bad i j)
      have hr : r ⊆ s := Finset.filter_subset _ _
      have hnr : i ∉ r := fun h' => (mem_filter.mp h').2 (self i)
      have hlt : r ⊂ s := ⟨hr,fun h' => hnr (h' hi)⟩
      obtain ⟨t,ht,hn,hb⟩ := ih r hlt (fun j hj =>
        (card_le_card (filter_subset_filter (bad j) hr)).trans (hd j (hr hj)))
      have hit : i ∉ t := fun h' => hnr (ht h')
      refine ⟨insert i t, insert_subset hi (Subset.trans ht hr), ?_, ?_⟩
      · have hn' : (s.filter (bad i)).card + r.card = s.card :=
          Finset.card_filter_add_card_filter_not (bad i)
        rw [card_insert_of_notMem hit, Nat.mul_succ]
        have hmax := hd i hi
        omega
      · intro j hj l hl hh
        rcases mem_insert.mp hj with hj0 | hjt <;> rcases mem_insert.mp hl with hl0 | hlt0
        · exact hj0.trans hl0.symm
        · exact False.elim ((mem_filter.mp (ht hlt0)).2 (hj0 ▸ hh))
        · exact False.elim ((mem_filter.mp (ht hjt)).2 (hl0 ▸ sym _ _ hh))
        · exact hb j hjt l hlt0 hh
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,Subset.rfl,by simp,by simp⟩

theorem counts {L T mM mT leftL leftT G : ℕ}
    (hM : L = 2*(2*mM+leftL)) (hT : T = G + (2*mT+leftT)) :
    L=4*mM+2*leftL ∧ T=G+2*mT+leftT := by omega

#print axioms row_error
#print axioms average_keep
#print axioms heavy_loss
#print axioms greedy
#print axioms counts
end Offset107
