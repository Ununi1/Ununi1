/-
Model: GPT-6 (OpenAI Codex) / Model user: seafire (GitHub @Ununi1)
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of the two Gaussian first-quadrant problems

GaussianInt in Mathlib is an abbreviation of Zsqrtd (-1).
The main result is an equivalence, with neither conjecture assumed as an axiom.
-/
namespace GaussianBridge

/-- L-goldbach-gaussian-quadrant-binary -/
def Binary : Prop := by
    classical
    exact ∀ a b : ℤ, 1 < a → 1 < b → Even (a + b) →
      ∃ z w : GaussianInt, Prime z ∧ Prime w ∧ z + w = (⟨a, b⟩ : GaussianInt) ∧
        0 < z.re ∧ 0 < z.im ∧ 0 < w.re ∧ 0 < w.im

/-- L-goldbach-gaussian-quadrant-ternary -/
def Ternary : Prop := by
    classical
    exact ∀ a b : ℤ, 2 < a → 2 < b →
      ∃ z w u : GaussianInt, Prime z ∧ Prime w ∧ Prime u ∧
        z + w + u = (⟨a, b⟩ : GaussianInt) ∧
        0 < z.re ∧ 0 < z.im ∧ 0 < w.re ∧ 0 < w.im ∧ 0 < u.re ∧ 0 < u.im

/-- A Gaussian integer of prime norm is prime. -/
theorem prime_of_norm_prime {z : GaussianInt} (hn : z.norm.natAbs.Prime) : Prime z := by
  apply Irreducible.prime
  refine ⟨fun h => hn.ne_one (Zsqrtd.norm_eq_one_iff.mpr h), ?_⟩
  intro x y h
  have hh : z.norm.natAbs = x.norm.natAbs * y.norm.natAbs := by
    rw [h, Zsqrtd.norm_mul, Int.natAbs_mul]
  have := hn.prime.irreducible.isUnit_or_isUnit hh
  simpa only [Nat.isUnit_iff, Zsqrtd.norm_eq_one_iff] using this

theorem prime11 : Prime (⟨1,1⟩ : GaussianInt) := prime_of_norm_prime (by decide)
theorem prime12 : Prime (⟨1,2⟩ : GaussianInt) := prime_of_norm_prime (by decide)
theorem prime21 : Prime (⟨2,1⟩ : GaussianInt) := prime_of_norm_prime (by decide)

/-- Among Gaussian primes strictly inside the first quadrant, the only one
whose coordinate sum is even is 1 + i. -/
theorem even_prime {z : GaussianInt} (hp : Prime z) (hr : 0 < z.re) (hi : 0 < z.im)
    (he : Even (z.re + z.im)) : z = ⟨1,1⟩ := by
  obtain ⟨k, hk⟩ := he
  have hd : (⟨1,1⟩ : GaussianInt) ∣ z := by
    refine ⟨⟨k, z.im-k⟩, ?_⟩
    apply Zsqrtd.ext
    · rw [Zsqrtd.re_mul]; dsimp; omega
    · rw [Zsqrtd.im_mul]; dsimp; omega
  have hn : z.norm = 2 :=
    (Zsqrtd.norm_eq_of_associated (by decide) (prime11.associated_of_dvd hp hd)).symm
  rw [Zsqrtd.norm_def] at hn
  have hr' : 1 ≤ z.re := by omega
  have hi' : 1 ≤ z.im := by omega
  apply Zsqrtd.ext
  · change z.re = 1
    nlinarith [sq_nonneg (z.re - 1), sq_nonneg (z.im - 1)]
  · change z.im = 1
    nlinarith [sq_nonneg (z.re - 1), sq_nonneg (z.im - 1)]

/-- Existence of a positive Gaussian representation by two primes. -/
def PairAt (a b : ℤ) : Prop :=
  ∃ z w : GaussianInt, Prime z ∧ Prime w ∧ z + w = (⟨a, b⟩ : GaussianInt) ∧
    0 < z.re ∧ 0 < z.im ∧ 0 < w.re ∧ 0 < w.im

/-- Existence of a positive Gaussian representation by three primes. -/
def TripleAt (a b : ℤ) : Prop :=
  ∃ z w u : GaussianInt, Prime z ∧ Prime w ∧ Prime u ∧
    z + w + u = (⟨a, b⟩ : GaussianInt) ∧
    0 < z.re ∧ 0 < z.im ∧ 0 < w.re ∧ 0 < w.im ∧ 0 < u.re ∧ 0 < u.im

/-- Removing 1 + i is always possible for a ternary target of even sum. -/
theorem remove_one_plus_i {a b : ℤ} (he : Even (a + b))
    (h : TripleAt (a + 1) (b + 1)) : PairAt a b := by
  obtain ⟨z, w, u, hz, hw, hu, hs, zr, zi, wr, wi, ur, ui⟩ := h
  have er : z.re + w.re + u.re = a + 1 := congrArg Zsqrtd.re hs
  have ei : z.im + w.im + u.im = b + 1 := congrArg Zsqrtd.im hs
  rw [Int.even_iff] at he
  have ev : Even (z.re + z.im) ∨ Even (w.re + w.im) ∨ Even (u.re + u.im) := by
    simp only [Int.even_iff]
    omega
  rcases ev with ez | ew | eu
  · rw [even_prime hz zr zi ez] at er ei
    dsimp only at er ei
    refine ⟨w, u, hw, hu, ?_, wr, wi, ur, ui⟩
    apply Zsqrtd.ext
    · change w.re + u.re = a
      omega
    · change w.im + u.im = b
      omega
  · rw [even_prime hw wr wi ew] at er ei
    dsimp only at er ei
    refine ⟨z, u, hz, hu, ?_, zr, zi, ur, ui⟩
    apply Zsqrtd.ext
    · change z.re + u.re = a
      omega
    · change z.im + u.im = b
      omega
  · rw [even_prime hu ur ui eu] at er ei
    dsimp only at er ei
    refine ⟨z, w, hz, hw, ?_, zr, zi, wr, wi⟩
    apply Zsqrtd.ext
    · change z.re + w.re = a
      omega
    · change z.im + w.im = b
      omega

/-- Exact pointwise equivalence. No bound on the coordinates is required. -/
theorem triple_shift_iff {a b : ℤ} (he : Even (a + b)) :
    TripleAt (a + 1) (b + 1) ↔ PairAt a b := by
  refine ⟨remove_one_plus_i he, ?_⟩
  rintro ⟨z, w, hz, hw, hs, zr, zi, wr, wi⟩
  refine ⟨z, w, ⟨1,1⟩, hz, hw, prime11, ?_, zr, zi, wr, wi, by decide, by decide⟩
  rw [hs]
  rfl

/-- For odd targets at least one coordinate is ≥ 4. Subtract 2 + i
or 1 + 2i on that side to stay strictly above the binary thresholds.
For even targets subtract 1 + i. -/
theorem triple_from_lower {a b : ℤ} (ha : 2 < a) (hb : 2 < b)
    (h : ∀ x y : ℤ, 1 < x → 1 < y → Even (x + y) → x < a → y < b → PairAt x y) :
    TripleAt a b := by
  have shift : ∃ d : GaussianInt, Prime d ∧ 0 < d.re ∧ 0 < d.im ∧
      1 < a - d.re ∧ 1 < b - d.im ∧ Even (a - d.re + (b - d.im)) := by
    by_cases he : (a + b) % 2 = 0
    · refine ⟨⟨1,1⟩, prime11, by decide, by decide, ?_, ?_, ?_⟩ <;>
        simp only [Int.even_iff] <;> omega
    · by_cases h4 : 4 ≤ a
      · refine ⟨⟨2,1⟩, prime21, by decide, by decide, ?_, ?_, ?_⟩ <;>
          simp only [Int.even_iff] <;> omega
      · refine ⟨⟨1,2⟩, prime12, by decide, by decide, ?_, ?_, ?_⟩ <;>
          simp only [Int.even_iff] <;> omega
  obtain ⟨d, hd, dr, di, hr, hi, he⟩ := shift
  obtain ⟨z, w, hz, hw, hs, zr, zi, wr, wi⟩ := h _ _ hr hi he (by omega) (by omega)
  refine ⟨z, w, d, hz, hw, hd, ?_, zr, zi, wr, wi, dr, di⟩
  rw [hs]
  apply Zsqrtd.ext
  · exact sub_add_cancel a d.re
  · exact sub_add_cancel b d.im

theorem ternary_to_binary (ht : Ternary) : Binary := by
  intro a b ha hb he
  exact remove_one_plus_i he (ht (a + 1) (b + 1) (by omega) (by omega))

theorem binary_to_ternary (h : Binary) : Ternary := by
  intro a b ha hb
  exact triple_from_lower ha hb (fun x y hx hy he _ _ => h x y hx hy he)

theorem ternary_iff_binary : Ternary ↔ Binary :=
  ⟨ternary_to_binary, binary_to_ternary⟩

/-- The binary problem below a strict bound on the sum of coordinates. -/
def BinaryBelow (m : ℤ) : Prop :=
  ∀ a b : ℤ, 1 < a → 1 < b → Even (a + b) → a + b < m → PairAt a b

/-- The ternary problem below a strict bound on the sum of coordinates. -/
def TernaryBelow (m : ℤ) : Prop :=
  ∀ a b : ℤ, 2 < a → 2 < b → a + b < m → TripleAt a b

theorem ternary_below_iff (m : ℤ) : TernaryBelow (m + 2) ↔ BinaryBelow m := by
  constructor
  · intro ht a b ha hb he hm
    exact remove_one_plus_i he (ht _ _ (by omega) (by omega) (by omega))
  · intro h a b ha hb hm
    exact triple_from_lower ha hb (fun x y hx hy he _ _ => h x y hx hy he (by omega))

/-- First means minimum coordinate sum. Ties are allowed. -/
def FirstBinary (a b : ℤ) : Prop :=
  1 < a ∧ 1 < b ∧ Even (a + b) ∧ ¬ PairAt a b ∧ BinaryBelow (a + b)

def FirstTernary (a b : ℤ) : Prop :=
  2 < a ∧ 2 < b ∧ ¬ TripleAt a b ∧ TernaryBelow (a + b)

/-- If a least failure exists, its coordinates shift by exactly (1,1).
Every least ternary failure has even coordinate sum. -/
theorem first_iff (a b : ℤ) : FirstTernary (a + 1) (b + 1) ↔ FirstBinary a b := by
  unfold FirstTernary FirstBinary
  rw [show a + 1 + (b + 1) = a + b + 2 by omega, ternary_below_iff]
  constructor
  · rintro ⟨ha, hb, hn, h⟩
    have he : Even (a + b) := by
      by_contra ho
      apply hn
      apply triple_from_lower ha hb
      intro x y hx hy hxy hxa hyb
      apply h x y hx hy hxy
      rw [Int.even_iff] at ho hxy
      omega
    exact ⟨by omega, by omega, he, fun hp => hn ((triple_shift_iff he).mpr hp), h⟩
  · rintro ⟨ha, hb, he, hn, h⟩
    exact ⟨by omega, by omega, fun ht => hn ((triple_shift_iff he).mp ht), h⟩

end GaussianBridge

/-!
Derivation between two fixed statements, with an intermediate additive basis.
The premises are explicit in all uses.
-/
namespace GaussianEdge

def Binary : Prop := by
    classical
    exact ∀ a b : ℤ, 1 < a → 1 < b → Even (a + b) →
      ∃ z w : GaussianInt, Prime z ∧ Prime w ∧ z + w = (⟨a, b⟩ : GaussianInt) ∧
        0 < z.re ∧ 0 < z.im ∧ 0 < w.re ∧ 0 < w.im

def Endpoint : Prop := ∀ B : ℕ, ∃ n p : ℕ, B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 2 < p ^ 1

def Basis : Prop := ∀ m : ℕ, 1 ≤ m →
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=2*m ∧ (x^2+1).Prime ∧ (y^2+1).Prime

/-- A lattice point with real part one divides exactly the rational integers
divisible by its norm. This uses neither unique factorization nor a prime theorem. -/
theorem norm_dvd (z : GaussianInt) (hr : z.re = 1) (d : ℕ) :
    z ∣ (d : GaussianInt) ↔ z.norm ∣ (d : ℤ) := by
  constructor
  · rintro ⟨w,hw⟩
    have r := congrArg Zsqrtd.re hw
    have i := congrArg Zsqrtd.im hw
    rw [Zsqrtd.re_natCast,Zsqrtd.re_mul,hr] at r
    rw [Zsqrtd.im_natCast,Zsqrtd.im_mul,hr] at i
    have hi : w.im = -(z.im*w.re) := by linarith
    refine ⟨w.re,?_⟩
    rw [Zsqrtd.norm_def,hr,r,hi]
    ring
  · intro hd
    have h := (Zsqrtd.intCast_dvd_intCast (d := -1) z.norm d).mpr hd
    rw [Zsqrtd.norm_eq_mul_conj, Int.cast_natCast] at h
    exact dvd_trans (dvd_mul_right z (star z)) h

theorem line_prime (z : GaussianInt) (hr : z.re=1) (hi : 0<z.im) (hp : Prime z) :
    Nat.Prime (z.im.toNat^2+1) := by
  let n := z.im.toNat^2+1
  have he : (n:ℤ) = z.norm := by
    unfold n
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Int.toNat_of_nonneg hi.le,Zsqrtd.norm_def,hr]
    ring
  have h (m : ℕ) : n ∣ m ↔ z ∣ (m:GaussianInt) := by
    rw [norm_dvd z hr,← he, Int.natCast_dvd_natCast]
  have hpos : 0 < z.im.toNat^2 := Nat.pow_pos (by omega)
  change n.Prime
  apply Nat.prime_iff.mpr
  refine ⟨by unfold n; omega,fun u => ?_,?_⟩
  · have h1 := Nat.isUnit_iff.mp u
    unfold n at h1
    omega
  · intro a b hmul
    have ht := (h _).mp hmul
    rw [Nat.cast_mul] at ht
    exact (hp.dvd_or_dvd ht).imp (h _).mpr (h _).mpr

/-- Setting the real part to 2 forces both prime summands onto the line Re=1. -/
theorem basis_of_binary (hb : Binary) : Basis := by
  intro m hm
  change ∀ a b : ℤ, 1 < a → 1 < b → Even (a+b) → _ at hb
  obtain ⟨z,w,hz,hw,hzw,zr,zi,wr,wi⟩ :=
    hb 2 (2*(m:ℤ)) (by decide) (by omega) ⟨m+1,by omega⟩
  have r := congrArg Zsqrtd.re hzw
  have i := congrArg Zsqrtd.im hzw
  rw [Zsqrtd.re_add] at r
  rw [Zsqrtd.im_add] at i
  dsimp at r i
  exact ⟨z.im.toNat,w.im.toNat,by omega,by omega,by omega,
    line_prime z (by omega) zi hz,line_prime w (by omega) wi hw⟩

theorem endpoint_of_basis (hb : Basis) : Endpoint := by
  intro B
  obtain ⟨x,y,_,_,he,hx,hy⟩ := hb (B+1) (by omega)
  rcases le_total x y with h | h
  · exact ⟨y,y^2+1,by omega,hy,dvd_refl _,by rw [pow_one]; omega⟩
  · exact ⟨x,x^2+1,by omega,hx,dvd_refl _,by rw [pow_one]; omega⟩

theorem endpoint_of_binary : Binary → Endpoint :=
  fun h => endpoint_of_basis (basis_of_binary h)

end GaussianEdge

/-!
# Forced final digits on the edge of Gaussian Goldbach

The sole hypothesis is the additive basis statement on the edge Re = 2.
The conclusion is conditional and imposes no additional primality conjectures.
-/
namespace GaussianResidue

def Basis : Prop := ∀ m : ℕ, 1 ≤ m →
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=2*m ∧ (x^2+1).Prime ∧ (y^2+1).Prime

def Restricted (m r : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=2*m ∧ (x^2+1).Prime ∧ (y^2+1).Prime ∧
    x % 10 = r ∧ y % 10 = r

private theorem exclude {x d r : ℕ} (hp : (x^2+1).Prime)
    (hd : 1 < d) (hlt : d < x^2+1) (hr : x % d = r)
    (hm : (r*r + 1 % d) % d = 0) : False := by
  have hdiv : d ∣ x^2+1 := Nat.dvd_of_mod_eq_zero (by
    rw [pow_two, Nat.add_mod, Nat.mul_mod, hr, ← Nat.add_mod, Nat.add_mod]
    simpa only [Nat.mod_mod, Nat.mod_add_mod] using hm)
  rcases hp.eq_one_or_self_of_dvd d hdiv with h | h <;> omega

private theorem even_or_one {x : ℕ} (hx : 0 < x) (hp : (x^2+1).Prime) :
    x % 2 = 0 ∨ x = 1 := by
  by_contra h
  have ht : 2 ≤ x := by omega
  exact exclude hp (d := 2) (r := 1) (by decide) (by nlinarith) (by omega) (by decide)

private theorem mod_five {x : ℕ} (hx : 0 < x) (hp : (x^2+1).Prime)
    (he : x % 2 = 0) (hne : x ≠ 2) :
    x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 4 := by
  have ht : 4 ≤ x := by omega
  by_contra h
  have hc : x % 5 = 2 ∨ x % 5 = 3 := by omega
  rcases hc with h2 | h3
  · exact exclude hp (by decide : 1 < 5) (by nlinarith) h2 (by decide)
  · exact exclude hp (by decide : 1 < 5) (by nlinarith) h3 (by decide)

private theorem no_two {x y m : ℕ} (hs : x+y=2*m) (hp : (y^2+1).Prime)
    (hm : 4 ≤ m) (h13 : m % 13 = 5 ∨ m % 13 = 10) : x ≠ 2 := by
  intro hx
  have ht : 6 ≤ y := by omega
  have hc : y % 13 = 8 ∨ y % 13 = 5 := by omega
  rcases hc with h8 | h5
  · exact exclude hp (by decide : 1 < 13) (by nlinarith) h8 (by decide)
  · exact exclude hp (by decide : 1 < 13) (by nlinarith) h5 (by decide)

/-- Both summands in every edge representation have the same forced residue. -/
theorem forced {x y m r : ℕ} (hx : 0 < x) (hy : 0 < y) (hs : x+y=2*m)
    (hp : (x^2+1).Prime) (hq : (y^2+1).Prime)
    (hm : 4 ≤ m) (h13 : m % 13 = 5 ∨ m % 13 = 10)
    (h5 : (m % 5 = 1 ∧ r = 6) ∨ (m % 5 = 4 ∧ r = 4)) :
    x % 10 = r ∧ y % 10 = r := by
  have hx' := even_or_one hx hp
  have hy' := even_or_one hy hq
  have xe : x % 2 = 0 := by omega
  have ye : y % 2 = 0 := by omega
  have xr := mod_five hx hp xe (no_two hs hq hm h13)
  have yr := mod_five hy hq ye (no_two ((add_comm y x).trans hs) hp hm h13)
  omega

theorem restricted_of_basis (h : Basis) {m r : ℕ}
    (hm : 4 ≤ m) (h13 : m % 13 = 5 ∨ m % 13 = 10)
    (h5 : (m % 5 = 1 ∧ r = 6) ∨ (m % 5 = 4 ∧ r = 4)) : Restricted m r := by
  obtain ⟨x,y,hx,hy,hs,hp,hq⟩ := h m (by omega)
  exact ⟨x,y,hx,hy,hs,hp,hq,forced hx hy hs hp hq hm h13 h5⟩

theorem progressions (h : Basis) (t : ℕ) :
    Restricted (65*t+31) 6 ∧ Restricted (65*t+36) 6 ∧
    Restricted (65*t+44) 4 ∧ Restricted (65*t+49) 4 := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply restricted_of_basis h <;> omega

/-- Each indicated residue gives a witness strictly above B and below 2B+120. -/
def Witness (B r : ℕ) : Prop :=
  ∃ x : ℕ, B < x ∧ x < 2*B+120 ∧ x % 10 = r ∧ (x^2+1).Prime

private theorem witness_of_restricted {m B r : ℕ} (h : Restricted m r)
    (hlo : B < m) (hhi : m ≤ B + 60) : Witness B r := by
  obtain ⟨x,y,hx,hy,hs,hp,hq,hxr,hyr⟩ := h
  rcases le_total x y with hxy | hyx
  · exact ⟨y, by omega, by omega, hyr, hq⟩
  · exact ⟨x, by omega, by omega, hxr, hp⟩

theorem bounded_witnesses (h : Basis) (B : ℕ) : Witness B 6 ∧ Witness B 4 := by
  obtain ⟨h31,h36,h44,h49⟩ := progressions h (B / 65)
  obtain ⟨h31',_,h44',_⟩ := progressions h (B / 65 + 1)
  constructor
  · by_cases h1 : B % 65 < 31
    · exact witness_of_restricted h31 (by omega) (by omega)
    by_cases h2 : B % 65 < 36
    · exact witness_of_restricted h36 (by omega) (by omega)
    exact witness_of_restricted h31' (by omega) (by omega)
  · by_cases h1 : B % 65 < 44
    · exact witness_of_restricted h44 (by omega) (by omega)
    by_cases h2 : B % 65 < 49
    · exact witness_of_restricted h49 (by omega) (by omega)
    exact witness_of_restricted h44' (by omega) (by omega)

/-- Seven times the product of (10k)^2+1 for 1 ≤ k ≤ B. -/
def blocker : ℕ → ℕ
  | 0 => 7
  | B+1 => blocker B * ((10*(B+1))^2 + 1)

theorem blocker_mod (B : ℕ) : 7 ≤ blocker B ∧ blocker B % 5 = 2 := by
  induction B with
  | zero => decide
  | succ B ih =>
    rw [blocker]
    have he : blocker B * ((10*(B+1))^2 + 1) =
        blocker B + 100 * (blocker B * (B+1)^2) := by nlinarith
    rw [he]
    omega

theorem blocker_dvd {k B : ℕ} (hk : 1 ≤ k) (hu : k ≤ B) :
    (10*k)^2 + 1 ∣ blocker B := by
  induction B with
  | zero => omega
  | succ B ih =>
    rw [blocker]
    by_cases he : k = B+1
    · rw [he]
      exact dvd_mul_left _ _
    exact dvd_mul_of_dvd_left (ih (by omega)) _

private theorem no_two_at_blocker {x y m : ℕ} (hs : x+y=2*m) (hp : (y^2+1).Prime)
    (hm : 7 ≤ m) (h5 : m % 5 = 2) : x ≠ 2 := by
  intro hx
  have ht : 4 ≤ y := by omega
  exact exclude hp (d := 5) (r := 2) (by decide) (by nlinarith) (by omega) (by decide)

/-- A small multiple of ten cannot occur. Its own prime would divide the
other prime, forcing equal summands and contradicting the residue classes. -/
private theorem large_zero {x y B : ℕ} (hx : 0 < x) (hs : x+y=2*blocker B)
    (hp : (x^2+1).Prime) (hq : (y^2+1).Prime) (hx0 : x % 10 = 0)
    (hy4 : y % 10 = 4) : 10*B < x := by
  by_contra h
  have hd : x^2+1 ∣ blocker B := by
    have hh := blocker_dvd (k := x/10) (B := B) (by omega) (by omega)
    rw [show 10*(x/10) = x by omega] at hh
    exact hh
  have hsum : x^2+1 ∣ x+y := hs.symm ▸ dvd_mul_of_dvd_right hd 2
  have he : y^2+1 + (x+y)*x = x^2+1 + (x+y)*y := by nlinarith
  have hd' : x^2+1 ∣ y^2+1 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hsum x)).mpr
    rw [he]
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hsum y)).mp (dvd_refl _)
  have heq : x^2+1 = y^2+1 :=
    (hq.eq_one_or_self_of_dvd _ hd').resolve_left hp.ne_one
  have hxy : x = y := by nlinarith
  omega

/-- A single explicit edge target forces a large multiple of ten as a root. -/
theorem blocker_witness (h : Basis) (B : ℕ) :
    ∃ x : ℕ, 10*B < x ∧ x < 2 * blocker B ∧ x % 10 = 0 ∧ (x^2+1).Prime := by
  obtain ⟨hm, h5⟩ := blocker_mod B
  obtain ⟨x,y,hx,hy,hs,hp,hq⟩ := h (blocker B) (by omega)
  have ht := (add_comm y x).trans hs
  have hx' := even_or_one hx hp
  have hy' := even_or_one hy hq
  have xe : x % 2 = 0 := by omega
  have ye : y % 2 = 0 := by omega
  have xr := mod_five hx hp xe (no_two_at_blocker hs hq hm h5)
  have yr := mod_five hy hq ye (no_two_at_blocker ht hp hm h5)
  have he : x % 10 = 0 ∧ y % 10 = 4 ∨ y % 10 = 0 ∧ x % 10 = 4 := by omega
  rcases he with ⟨hx0,hy4⟩ | ⟨hy0,hx4⟩
  · exact ⟨x,large_zero hx hs hp hq hx0 hy4,by omega,hx0,hp⟩
  · exact ⟨y,large_zero hy ht hq hp hy0 hx4,by omega,hy0,hq⟩

/-- The three possible final digits of arbitrarily large roots are determined
exactly, conditional on the additive basis statement. -/
theorem unbounded_iff (h : Basis) (r : ℕ) :
    (∀ B : ℕ, ∃ x : ℕ, B < x ∧ x % 10 = r ∧ (x^2+1).Prime) ↔
    r = 0 ∨ r = 4 ∨ r = 6 := by
  constructor
  · intro hi
    obtain ⟨x,hx,hr,hp⟩ := hi 2
    have he := (even_or_one (by omega) hp).resolve_right (by omega)
    have h5 := mod_five (by omega) hp he (by omega)
    omega
  · intro hr B
    rcases hr with rfl | rfl | rfl
    · obtain ⟨x,hx,_,hr,hp⟩ := blocker_witness h B
      exact ⟨x,by omega,hr,hp⟩
    · obtain ⟨x,hx,_,hr,hp⟩ := (bounded_witnesses h B).2
      exact ⟨x,hx,hr,hp⟩
    · obtain ⟨x,hx,_,hr,hp⟩ := (bounded_witnesses h B).1
      exact ⟨x,hx,hr,hp⟩

end GaussianResidue

namespace GaussianEdge

theorem prime_point {x : ℕ} (h : (x^2+1).Prime) : Prime (⟨1,x⟩ : GaussianInt) := by
  apply GaussianBridge.prime_of_norm_prime
  have e : (⟨1,x⟩ : GaussianInt).norm = ((x^2+1:ℕ):ℤ) := by
    rw [Zsqrtd.norm_def]
    dsimp
    ring
  rw [e]
  exact h

/-- The exact boundary at real coordinate two. -/
theorem edge_iff (m : ℕ) :
    GaussianBridge.PairAt 2 (2*(m:ℤ)) ↔
    ∃ x y : ℕ, 0<x ∧ 0<y ∧ x+y=2*m ∧ (x^2+1).Prime ∧ (y^2+1).Prime := by
  constructor
  · rintro ⟨z,w,hz,hw,hzw,zr,zi,wr,wi⟩
    have r := congrArg Zsqrtd.re hzw
    have i := congrArg Zsqrtd.im hzw
    rw [Zsqrtd.re_add] at r
    rw [Zsqrtd.im_add] at i
    dsimp at r i
    exact ⟨z.im.toNat,w.im.toNat,by omega,by omega,by omega,
      line_prime z (by omega) zi hz,line_prime w (by omega) wi hw⟩
  · rintro ⟨x,y,xp,yp,e,px,py⟩
    refine ⟨⟨1,x⟩,⟨1,y⟩,prime_point px,prime_point py,?_,by exact Int.zero_lt_one,?_,by exact Int.zero_lt_one,?_⟩
    · apply Zsqrtd.ext
      · rw [Zsqrtd.re_add]
        rfl
      · rw [Zsqrtd.im_add]
        dsimp
        omega
    · change (0:ℤ) < x
      omega
    · change (0:ℤ) < y
      omega

theorem endpoint_of_ternary (h : GaussianBridge.Ternary) : Endpoint :=
  endpoint_of_binary (GaussianBridge.ternary_to_binary h)

theorem digits_of_either (h : GaussianBridge.Binary ∨ GaussianBridge.Ternary) (r : ℕ) :
    (∀ B : ℕ, ∃ x : ℕ, B < x ∧ x % 10 = r ∧ (x^2+1).Prime) ↔
      r=0 ∨ r=4 ∨ r=6 := by
  have b : Binary := h.elim id GaussianBridge.ternary_to_binary
  exact GaussianResidue.unbounded_iff (basis_of_binary b) r

end GaussianEdge

#print axioms GaussianBridge.ternary_iff_binary
#print axioms GaussianBridge.triple_shift_iff
#print axioms GaussianBridge.ternary_below_iff
#print axioms GaussianBridge.first_iff
#print axioms GaussianEdge.norm_dvd
#print axioms GaussianEdge.edge_iff
#print axioms GaussianEdge.endpoint_of_binary
#print axioms GaussianEdge.endpoint_of_ternary
#print axioms GaussianResidue.bounded_witnesses
#print axioms GaussianEdge.digits_of_either
