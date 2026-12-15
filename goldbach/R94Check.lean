import Mathlib

/- GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
Finite deductions for seafire's two-sided shifts.
Analytic sieve inputs, numerical quadrature and the corners bound are external. -/

namespace R94

open Finset

/-- A squarefree rough number has k prime factors, m of them marked.
    The flag records a product of two factors both above the upper threshold. -/
def keep (k : ℕ) (flag : Bool) : ℕ := if k ≤ 2 ∧ flag = false then 1 else 0
def single (k m : ℕ) : ℕ := if 3 ≤ k ∧ k ≤ 4 ∧ m = 1 then 1 else 0
def emptyMark (k m : ℕ) : ℕ := if 3 ≤ k ∧ k ≤ 4 ∧ m = 0 then 1 else 0

theorem markPoint (k m : ℕ) (flag : Bool) (bound : m ≤ 1 → k ≤ 4) :
    2 ≤ 2 * keep k flag + m + single k m + 2 * emptyMark k m + 2 * flag.toNat := by
  cases flag <;> simp [keep, single, emptyMark]
  split_ifs <;> omega

/-- Counting marks with nonnegative weights, before the analytic bounds. -/
theorem markSum {α : Type*} (S : Finset α) (k m : α → ℕ) (flag : α → Bool)
    (w : α → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (bound : ∀ i ∈ S, m i ≤ 1 → k i ≤ 4) :
    (∑ i ∈ S, w i) - (∑ i ∈ S, w i * m i) / 2 -
      (∑ i ∈ S, w i * single (k i) (m i)) / 2 -
      (∑ i ∈ S, w i * emptyMark (k i) (m i)) -
      (∑ i ∈ S, w i * (flag i).toNat) ≤
      ∑ i ∈ S, w i * keep (k i) (flag i) := by
  rw [Finset.sum_div, Finset.sum_div]
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h : (2 : ℝ) ≤ 2 * keep (k i) (flag i) + m i + single (k i) (m i) +
      2 * emptyMark (k i) (m i) + 2 * (flag i).toNat := by
    exact_mod_cast markPoint (k i) (m i) (flag i) (bound i hi)
  linarith [mul_le_mul_of_nonneg_left h (hw i hi)]

noncomputable def margin (F U C E G : ℝ) := F - U - (C + 2 * E + 2 * G) / (4999/10000)

theorem margin150 (F U C E G : ℝ)
    (hF : 338872616 ≤ 10^8 * F) (hU : 10^8 * U ≤ 224279057)
    (hC : 10^8 * C ≤ 46258032) (hE : 10^8 * E ≤ 5008127)
    (hG : 10^8 * G ≤ 200001) :
    122 / 10000 < margin F U C E G := by
  unfold margin
  linarith

theorem margin125 (F U C E G : ℝ)
    (hF : 439426119 ≤ 10^8 * F) (hU : 10^8 * U ≤ 300922349)
    (hC : 10^8 * C ≤ 54870930) (hE : 10^8 * E ≤ 2266616)
    (hG : 10^8 * G ≤ 4000534) :
    366 / 10000 < margin F U C E G := by
  unfold margin
  linarith

theorem margin167 (F U C E G : ℝ)
    (hF : 275994531 ≤ 10^8 * F) (hU : 10^8 * U ≤ 114039098)
    (hC : 10^8 * C ≤ 38872071) (hE : 10^8 * E ≤ 20916046)
    (hG : 10^8 * G ≤ 40001) :
    354 / 100000 < margin F U C E G := by
  unfold margin
  linarith

/-- The pair of congruences determines the shift modulo the product. -/
theorem inverseShift (p d t z j k : ℤ) (cop : IsCoprime t z)
    (inv : t * j = 1 + z * k) :
    (t ∣ p - d ∧ z ∣ p + d) ↔ t * z ∣ d - p * (1 - 2 * t * j) := by
  let d₀ := p * (1 - 2 * t * j)
  have ht : t ∣ p - d₀ := ⟨2 * p * j, by dsimp [d₀]; ring⟩
  have hz : z ∣ p + d₀ := by
    refine ⟨-2 * p * k, ?_⟩
    dsimp [d₀]
    linear_combination -2 * p * inv
  change _ ↔ t * z ∣ d - d₀
  constructor
  · rintro ⟨h₁, h₂⟩
    apply cop.mul_dvd
    · rw [show d - d₀ = p - d₀ - (p - d) by ring]
      exact dvd_sub ht h₁
    · rw [show d - d₀ = p + d - (p + d₀) by ring]
      exact dvd_sub h₂ hz
  · intro h
    constructor
    · rw [show p - d = p - d₀ - (d - d₀) by ring]
      exact dvd_sub ht (dvd_trans (dvd_mul_right t z) h)
    · rw [show p + d = p + d₀ + (d - d₀) by ring]
      exact dvd_add hz (dvd_trans (dvd_mul_left z t) h)

/-- A shift in a fixed admissible class cannot be zero. -/
theorem nonzero (p d t : ℤ) (ht : ¬ t ∣ p) (hd : t ∣ p - d) : d ≠ 0 := by
  intro h
  subst d
  exact ht (by simpa using hd)

/-- Optional steps are selected independently on the two axes. -/
def choice : List ℤ → ℤ → Prop
  | [], a => a = 0
  | h :: l, a => choice l a ∨ choice l (a - h)

/-- At each stage both opposite corners and at least one other corner remain. -/
def starts (T : ℤ → ℤ → Prop) : List ℤ → ℤ → ℤ → Prop
  | [], x, y => T x y
  | h :: l, x, y =>
    starts T l x y ∧ starts T l (x+h) (y+h) ∧
    (starts T l (x+h) y ∨ starts T l x (y+h))

/-- The three coordinate projections suffice to recover all mixed choices.
    This theorem makes no assertion that the missing vertex belongs to T. -/
theorem fillCube (T : ℤ → ℤ → Prop) (X Y S : ℤ → Prop)
    (base : ∀ x y, T x y → X x ∧ Y y ∧ S (x+y)) (l : List ℤ) :
    ∀ x y, starts T l x y → ∀ a b, choice l a → choice l b →
      X (x+a) ∧ Y (y+b) ∧ S (x+a+(y+b)) := by
  induction l with
  | nil =>
    intro x y xy a b ha hb
    simp only [choice] at ha hb
    subst a b
    simpa using base x y xy
  | cons h l ih =>
    intro x y xy a b ha hb
    obtain ⟨u, v, w⟩ := (show starts T l x y ∧ starts T l (x+h) (y+h) ∧
      (starts T l (x+h) y ∨ starts T l x (y+h)) from xy)
    have mid (i j : ℤ) (hi : choice l i) (hj : choice l j) :
        S (x+i+(y+j)+h) := by
      rcases w with w|w
      · rw [show x+i+(y+j)+h = x+h+i+(y+j) by ring]
        exact (ih _ _ w i j hi hj).2.2
      · rw [show x+i+(y+j)+h = x+i+(y+h+j) by ring]
        exact (ih _ _ w i j hi hj).2.2
    simp only [choice] at ha hb
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact ih _ _ u a b ha hb
    · have low := ih _ _ u a (b-h) ha hb
      have high := ih _ _ v a (b-h) ha hb
      refine ⟨low.1, ?_, ?_⟩
      · simpa only [show y+h+(b-h) = y+b by ring] using high.2.1
      · simpa only [show x+a+(y+(b-h))+h = x+a+(y+b) by ring] using mid a (b-h) ha hb
    · have low := ih _ _ u (a-h) b ha hb
      have high := ih _ _ v (a-h) b ha hb
      refine ⟨?_, low.2.1, ?_⟩
      · simpa only [show x+h+(a-h) = x+a by ring] using high.1
      · simpa only [show x+(a-h)+(y+b)+h = x+a+(y+b) by ring] using mid (a-h) b ha hb
    · simpa only [show x+h+(a-h) = x+a by ring, show y+h+(b-h) = y+b by ring]
        using ih _ _ v (a-h) (b-h) ha hb

theorem cross (N p d t u z v A B i j : ℤ)
    (hm : p - d = t * u) (hp : p + d = z * v) (ha : A = t*i) (hb : B = z*j) :
    (p+A+B) - (d+B-A) = t * (u + 2*i) ∧
    (p+A+B) + (d+B-A) = z * (v + 2*j) ∧
    N - (p+A+B) + (d+B-A) = N - t * (u + 2*i) ∧
    N - (p+A+B) - (d+B-A) = N - z * (v + 2*j) := by
  constructor
  · linear_combination hm + 2 * ha
  constructor
  · linear_combination hp + 2 * hb
  constructor
  · linear_combination -hm - 2 * ha
  · linear_combination -hp - 2 * hb

end R94

#print axioms R94.markPoint
#print axioms R94.markSum
#print axioms R94.margin150
#print axioms R94.margin125
#print axioms R94.margin167
#print axioms R94.inverseShift
#print axioms R94.nonzero
#print axioms R94.fillCube
#print axioms R94.cross
