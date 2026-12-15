import Mathlib

/- GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
Finite sampling with replacement for the two cross-row constructions.
This calculation does not use an independence assumption on primes. -/

namespace CrossDraw100
open Finset

variable {K U : Type*} [Fintype K] [Fintype U] [DecidableEq U]

/-- The number of successful ordered samples for one fixed neighbourhood. -/
theorem count_samples (n : ℕ) (C : Finset U) :
    (univ.filter (fun f : Fin n → U => ∀ i, f i ∈ C)).card = C.card ^ n := by
  have eq : (univ.filter (fun f : Fin n → U => ∀ i, f i ∈ C)) =
      Fintype.piFinset (fun _ : Fin n => C) := by
    ext f
    simp
  rw [eq, Fintype.card_piFinset_const]

/-- The weighted number of common neighbours averaged over the sample space.
    Both sides are multiplied by the number of samples. -/
theorem common_mass (n : ℕ) (G : K → Finset U) (p : K → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1) :
    (∑ k, p k * ((G k).card : ℝ))^n ≤
      ∑ f : Fin n → U, ∑ k, if (∀ i, f i ∈ G k) then p k else 0 := by
  have hj := (convexOn_pow (𝕜 := ℝ) n).map_sum_le
    (fun k (_ : k ∈ (univ : Finset K)) => hp k) hs
    (fun k (_ : k ∈ (univ : Finset K)) =>
      show ((G k).card : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr (Nat.cast_nonneg _))
  simp only [smul_eq_mul] at hj
  refine hj.trans ?_
  rw [Finset.sum_comm (s := (univ : Finset (Fin n → U)))]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, count_samples,
    Nat.cast_pow, mul_comm]

/-- Deleting all specified bad draws still leaves a draw of large common mass
    whenever the Jensen lower bound beats both costs. -/
theorem retain (n : ℕ) (G : K → Finset U) (p : K → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (B : Finset (Fin n → U)) (c : ℝ) (hc : 0 ≤ c)
    (margin : (B.card : ℝ) + (Fintype.card U : ℝ)^n * c <
      (∑ k, p k * ((G k).card : ℝ))^n) :
    ∃ f : Fin n → U, f ∉ B ∧ c < ∑ k, if (∀ i, f i ∈ G k) then p k else 0 := by
  by_contra! h
  have bound : (∑ f : Fin n → U, ∑ k, if (∀ i, f i ∈ G k) then p k else 0) ≤
      ∑ f : Fin n → U, ((if f ∈ B then (1:ℝ) else 0) + c) := by
    apply Finset.sum_le_sum
    intro f _
    by_cases hm : f ∈ B
    · rw [ite_eq_left hm]
      calc
        _ ≤ ∑ k, p k := by
          refine Finset.sum_le_sum fun k _ => ?_
          split <;> simp [hp]
        _ ≤ 1+c := by rw [hs]; linarith
    · rw [ite_eq_right hm, zero_add]
      exact h f hm
  have contra := (common_mass n G p hp hs).trans bound
  simp [Finset.sum_add_distrib] at contra
  exact margin.not_ge contra

#print axioms count_samples
#print axioms common_mass
#print axioms retain
end CrossDraw100
