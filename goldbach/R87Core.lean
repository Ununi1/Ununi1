import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- R87. Exact finite identities, logarithmic capacities and level inequalities.
GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
Analytic distribution and sieve estimates are separate. -/

noncomputable section
namespace R87
open Finset
open scoped Classical

def sift (A : Finset ℕ) (P : ℕ → Prop) (z : ℕ) : Finset ℕ :=
  A.filter fun n => ∀ p, p < z → P p → ¬ p ∣ n

def mark (A : Finset ℕ) (r : ℕ) : Finset ℕ := A.filter (r ∣ ·)

theorem mark_sift (A : Finset ℕ) (P : ℕ → Prop) (r z : ℕ) :
    mark (sift A P z) r = sift (mark A r) P z := by
  ext n
  simp only [mark, sift, mem_filter]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

theorem step (A : Finset ℕ) (P : ℕ → Prop) (z : ℕ) :
    (sift A P z).card = (sift A P (z+1)).card +
      if P z then (sift (mark A z) P z).card else 0 := by
  have split : sift A P (z+1) = (sift A P z).filter (fun n => ¬ (P z ∧ z ∣ n)) := by
    ext n
    simp only [sift, mem_filter]
    constructor
    · intro h
      exact ⟨⟨h.1, fun p hp => h.2 p (by omega)⟩,
        fun hz => h.2 z (by omega) hz.1 hz.2⟩
    · intro h
      refine ⟨h.1.1, ?_⟩
      intro p hp pp dp
      by_cases he : p = z
      · subst p
        exact h.2 ⟨pp,dp⟩
      exact h.1.2 p (by omega) pp dp
  rw [split, ← mark_sift]
  by_cases hz : P z
  · simp only [hz, true_and, ite_true, mark, add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := sift A P z) (z ∣ ·)).symm
  · simp [hz]

theorem buchstab (A : Finset ℕ) (P : ℕ → Prop) {h z : ℕ} (hz : h ≤ z) :
    (sift A P h).card = (sift A P z).card +
      ∑ r ∈ (Ico h z).filter P, (sift (mark A r) P r).card := by
  rw [Finset.sum_filter]
  induction z, hz using Nat.le_induction with
  | base => simp
  | succ z hz ih =>
    rw [sum_Ico_succ_top hz, ih, step A P z]
    omega

theorem doubleCount (A Q : Finset ℕ) :
    ∑ n ∈ A, (Q.filter (· ∣ n)).card = ∑ r ∈ Q, (mark A r).card := by
  have h (X : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
      (X.filter p).card = ∑ n ∈ X, if p n then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp only [mark, h]
  rw [sum_comm]

theorem weightSum (A Q : Finset ℕ) :
    ∑ n ∈ A, ((2 : ℤ) - (Q.filter (· ∣ n)).card) =
      2 * (A.card : ℤ) - ∑ r ∈ Q, ((mark A r).card : ℤ) := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (doubleCount A Q)
  simp only [Nat.cast_sum] at h
  rw [sum_sub_distrib, h, sum_const, nsmul_eq_mul, mul_comm]

theorem weightCorrection (k ν : ℕ) :
    (2 : ℤ) - ν - (if 3 ≤ k then max (2 - (ν : ℤ)) 0 else 0) ≤
      if k ≤ 2 then 2 else 0 := by
  split_ifs <;> omega

/- Greedy distribution of a decreasing list of logarithmic prime sizes.
The pointwise square conditions suffice without an ordering assumption. -/
def squares : List ℝ → ℝ → Prop
  | [], _ => True
  | x :: xs, d => 2*x < d ∧ squares xs (d-x)

theorem twoBins (xs : List ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : squares xs (a+b)) :
    ∃ ys zs : List ℝ, xs.Perm (ys ++ zs) ∧ ys.sum ≤ a ∧ zs.sum ≤ b := by
  induction xs generalizing a b with
  | nil => exact ⟨[], [], .refl [], ha, hb⟩
  | cons x xs ih =>
    rw [squares] at hs
    by_cases h : x ≤ a
    · have ht : squares xs (a-x+b) := by rw [show a-x+b = a+b-x by ring]; exact hs.2
      obtain ⟨ys,zs,hp,hy,hz⟩ := ih (sub_nonneg.mpr h) hb ht
      exact ⟨x::ys,zs,hp.cons x,by rw [List.sum_cons]; linarith,hz⟩
    · have h' : x ≤ b := by linarith [hs.1]
      have ht : squares xs (a+(b-x)) := by rw [show a+(b-x) = a+b-x by ring]; exact hs.2
      obtain ⟨ys,zs,hp,hy,hz⟩ := ih ha (sub_nonneg.mpr h') ht
      exact ⟨ys,x::zs,(hp.cons x).trans List.perm_middle.symm,hy, by rw [List.sum_cons]; linarith⟩

def cap (x : ℝ) : ℝ := min ((1+x)/2) (57/64-3*x/2)

theorem capSquare (x : ℝ) : 2*x < cap x ↔ x < 57/224 := by
  rw [cap, lt_min_iff]
  constructor
  · intro h; linarith [h.2]
  · intro h; constructor <;> linarith

theorem capSplit (x : ℝ) :
    cap x = if x ≤ 25/128 then (1+x)/2 else 57/64-3*x/2 := by
  rw [cap]
  split
  · exact min_eq_left (by linarith)
  · exact min_eq_right (by linarith)

theorem capResidual {x y p q : ℝ} (hxy : x ≤ y) (hpq : y-x ≤ q-p) :
    cap y - q ≤ cap x - p := by
  rw [capSplit, capSplit]
  split_ifs <;> linarith

theorem legalLevel {w T : ℝ} (h : T < cap w) :
    2*T - w < 1 ∧ 7/32 + 2*T + 3*w < 2 ∧
    (2 + 2*(7/32))*T + (3 - 4*(7/32))*w < 2 ∧ T < 3/5 := by
  rw [cap, lt_min_iff] at h
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [h.1,h.2]

theorem weightedBand {a b t : ℝ}
    (h : (a = 1/6 ∧ b = 233/1000) ∨ (a = 1/5 ∧ b = 204/1000))
    (ha : a ≤ t) (hb : t ≤ b) :
    2*t < cap t ∧ a < cap t - t ∧ cap t - t < 3*a := by
  rw [capSplit]
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> split_ifs <;>
    refine ⟨?_,?_,?_⟩ <;> linarith

#print axioms buchstab
#print axioms weightSum
#print axioms weightCorrection
#print axioms twoBins
#print axioms capSquare
#print axioms capSplit
#print axioms capResidual
#print axioms legalLevel
#print axioms weightedBand

end R87
