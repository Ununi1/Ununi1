import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- R87 tail. GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
Finite threshold transfer and nested weighted counts.
The distribution estimates required by the hypotheses are not formalized here. -/

noncomputable section
namespace R87Integral
open Finset
open scoped Classical

def a : ℝ := 201/800
def z : ℝ := 13637/50000
def U : ℝ := 3389423/1000000
def H : ℝ := 37696659/100000000
def fee (x : ℝ) : ℝ := U * Real.log (x*(1-a)/(a*(1-x)))

theorem start :
    H < 13662690172/10000000000 - 505833/1000000 -
      U*(14264062727/100000000000) := by
  norm_num [U,H]

theorem expPoly {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (h : x < 1 + y + y^2/2 + y^3/6 + y^4/24 + y^5/120) :
    Real.log x < y := by
  rw [Real.log_lt_iff_lt_exp hx]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg hy 6)
  convert h using 1
  norm_num [Finset.sum_range_succ, Nat.factorial]


theorem threeElevenths :
    (3:ℝ)/10000 < H - fee (3/11) := by
  have h : Real.log ((3/11)*(1-a)/(a*(1-3/11))) < 111128/1000000 := by
    apply expPoly <;> norm_num [a]
  unfold H fee U
  linarith

theorem beyond :
    (9:ℝ)/100000 < H - fee z := by
  have h : Real.log (z*(1-a)/(a*(1-z))) < 1111917/10000000 := by
    apply expPoly <;> norm_num [a,z]
  unfold H fee U
  linarith

variable {ι : Type*}

def above (A : Finset ι) (t : ι → ℝ) (x : ℝ) := A.filter fun i => x < t i

def slice (A : Finset ι) (t : ι → ℝ) (x y : ℝ) :=
  A.filter fun i => x < t i ∧ t i ≤ y

theorem partition (A : Finset ι) (t : ι → ℝ) {x y : ℝ} (h : x ≤ y) :
    (above A t x).card = (above A t y).card + (slice A t x y).card := by
  have h₁ : (above A t x).filter (fun i => y < t i) = above A t y := by
    ext i
    simp only [above,mem_filter]
    exact ⟨fun v => ⟨v.1.1,v.2⟩, fun v => ⟨⟨v.1,h.trans_lt v.2⟩,v.2⟩⟩
  have h₂ : (above A t x).filter (fun i => ¬ y < t i) = slice A t x y := by
    ext i
    simp [above,slice,and_assoc]
  rw [← h₁, ← h₂]
  exact (Finset.card_filter_add_card_filter_not _).symm

theorem transfer (A : Finset ι) (t : ι → ℝ) (G M x : ℝ)
    (hx : a ≤ x)
    (initial : H*M ≤ G + (above A t a).card)
    (loss : ((slice A t a x).card : ℝ) ≤ fee x*M) :
    (H-fee x)*M ≤ G + (above A t x).card := by
  rw [partition A t hx, Nat.cast_add] at initial
  linarith

theorem threshold (A : Finset ι) (t : ι → ℝ) (G M : ℝ) (hm : 0 < M)
    (initial : H*M ≤ G + (above A t a).card)
    (loss : ((slice A t a z).card : ℝ) ≤ fee z*M) :
    9/100000*M < G + (above A t z).card := by
  exact (mul_lt_mul_of_pos_right beyond hm).trans_le
    (transfer A t G M z (by norm_num [a,z]) initial loss)

def f (x : ℝ) : ℝ := 4*x*(1-x)

theorem monoF {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1/2) : f x ≤ f y := by
  unfold f
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy)
    (show 0 ≤ 1-x-y by linarith)]

theorem oneStep {x y t : ℝ} (hxy : x ≤ y) (ht : t ≤ 1/2) :
    (if y < t then f y - f x else 0) ≤ f (min t y) - f (min t x) := by
  split
  next h =>
    rw [min_eq_right h.le, min_eq_right (hxy.trans h.le)]
  next =>
    exact sub_nonneg.mpr (monoF (min_le_min_left _ hxy) ((min_le_left _ _).trans ht))

theorem onePoint (v : ℕ → ℝ) (hv : Monotone v) (h0 : v 0 = 0)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    ∑ j ∈ range n, (if v (j+1) < t then f (v (j+1)) - f (v j) else 0) ≤ f t := by
  calc
    _ ≤ ∑ j ∈ range n, (f (min t (v (j+1))) - f (min t (v j))) := by
      exact sum_le_sum fun j _ => oneStep (hv (Nat.le_succ _)) ht'
    _ = f (min t (v n)) := by
      rw [Finset.sum_range_sub (fun j => f (min t (v j)))]
      simp [h0,min_eq_right ht,f]
    _ ≤ _ := monoF (min_le_left _ _) ht'

theorem nestedCounts (A : Finset ι) (t : ι → ℝ)
    (ht : ∀ i ∈ A, 0 ≤ t i ∧ t i ≤ 1/2)
    (v : ℕ → ℝ) (hv : Monotone v) (h0 : v 0 = 0) (n : ℕ) :
    ∑ j ∈ range n, (f (v (j+1))-f (v j))*((above A t (v (j+1))).card : ℝ) ≤
      ∑ i ∈ A, f (t i) := by
  calc
    _ = ∑ j ∈ range n, ∑ i ∈ A,
        (if v (j+1) < t i then f (v (j+1)) - f (v j) else 0) := by
      refine sum_congr rfl ?_
      intro j _
      rw [← Finset.sum_filter]
      simp [above,mul_comm,sub_mul]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact sum_le_sum fun i hi => onePoint v hv h0 n (ht i hi).1 (ht i hi).2

theorem finalDifference :
    (-1691097:ℝ)/1000000 < 6422369/10000000 - 7/3 := by norm_num

#print axioms start
#print axioms expPoly
#print axioms threeElevenths
#print axioms beyond
#print axioms partition
#print axioms transfer
#print axioms threshold
#print axioms monoF
#print axioms oneStep
#print axioms onePoint
#print axioms nestedCounts
#print axioms finalDifference

end R87Integral
