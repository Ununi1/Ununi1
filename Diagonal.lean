import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A correction to the proposed character-coordinate argument in Z[C₂].
No conjecture is assumed. The final theorem identifies the outstanding
number-theoretic assertion without claiming to prove it.
-/
namespace PairModel

-- The image of a + bT under evaluation at 1 and -1, where T² = 1.
def Lattice (x y : ℤ) : Prop := x % 2 = y % 2
def UnitPair (x y : ℤ) : Prop := (x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1)

-- Every irreducible of this ring has the following necessary property.
-- We only require its factorization condition, so even units are allowed.
def NoSplit (x y : ℤ) : Prop := Lattice x y ∧
  ∀ a b c d : ℤ, Lattice a b → Lattice c d → x = a*c → y = b*d →
    UnitPair a b ∨ UnitPair c d

theorem coordinates (x y : ℤ) :
    Lattice x y ↔ ∃ a b : ℤ, x = a+b ∧ y = a-b := by
  unfold Lattice
  constructor
  · intro h
    exact ⟨(x+y)/2, (x-y)/2, by omega, by omega⟩
  · rintro ⟨a,b,ha,hb⟩
    omega

theorem product (a b c d : ℤ) :
    (a*c+b*d)+(a*d+b*c) = (a+b)*(c+d) ∧
    (a*c+b*d)-(a*d+b*c) = (a-b)*(c-d) := by
  constructor <;> ring

theorem swap {x y : ℤ} (h : NoSplit x y) : NoSplit y x := by
  obtain ⟨he,h⟩ := h
  refine ⟨Eq.symm he, ?_⟩
  intro a b c d ha hc hy hx
  exact (h b a d c (Eq.symm ha) (Eq.symm hc) hx hy).imp And.symm And.symm

def Small (x : ℤ) := x = 1 ∨ x = -1 ∨ x = 2 ∨ x = -2

theorem small_coord {x y : ℤ} (h : NoSplit x y) : Small x ∨ Small y := by
  obtain ⟨he,h⟩ := h
  unfold Lattice at he
  unfold Small
  by_cases hodd : x % 2 = 1
  · have e := h x 1 1 y (by unfold Lattice; omega) (by unfold Lattice; omega)
      (by ring) (by ring)
    unfold UnitPair at e
    omega
  by_cases hx : x % 4 = 2
  · have e := h (x/2) 1 2 y (by unfold Lattice; omega) (by unfold Lattice; omega)
      (by omega) (by ring)
    unfold UnitPair at e
    omega
  by_cases hy : y % 4 = 2
  · have e := h 1 (y/2) x 2 (by unfold Lattice; omega) (by unfold Lattice; omega)
      (by ring) (by omega)
    unfold UnitPair at e
    omega
  have e := h 2 2 (x/2) (y/2) (by unfold Lattice; omega) (by unfold Lattice; omega)
    (by omega) (by omega)
  unfold UnitPair at e
  omega

-- A proper odd divisor of one coordinate produces a nontrivial factorization.
theorem reject {x y : ℤ} (h : NoSplit x y) (d : ℤ)
    (hd : d % 2 = 1) (hl : 1 < d) (hb : d < x) (hv : d ∣ x) : False := by
  obtain ⟨c,hc⟩ := hv
  have he := h.1
  unfold Lattice at he
  have hm : c % 2 = y % 2 := by rw [hc,Int.mul_emod,hd,one_mul, Int.emod_emod] at he; exact he
  have e := h.2 d 1 c y hd hm hc (by ring)
  unfold UnitPair at e
  rcases e with ⟨h₁,_⟩ | ⟨h₂,_⟩
  · omega
  · rcases h₂ with h₂ | h₂ <;> rw [h₂] at hc <;> linarith


private theorem lift_coord_divisor {x : ℤ} {d : ℕ} (hx : 0 ≤ x) (hd : d ∣ x.natAbs) :
    (d : ℤ) ∣ x := by
  have he : (x.natAbs : ℤ) = x := by omega
  rw [← he]
  exact_mod_cast hd

theorem odd_iff {x y : ℤ} (hx : 3 ≤ x) (hy : y = 1 ∨ y = -1) (h : Lattice x y) :
    NoSplit x y ↔ Nat.Prime x.natAbs := by
  constructor
  · intro hn
    refine Nat.prime_def_lt'.mpr ⟨by omega, ?_⟩
    intro d hd hlt hv
    have hdiv := lift_coord_divisor (by omega : 0 ≤ x) hv
    refine reject hn (d : ℤ) ?_ (by omega) (by omega) hdiv
    by_contra he
    have ht := dvd_trans (by omega : (2 : ℤ) ∣ (d : ℤ)) hdiv
    unfold Lattice at h
    omega
  · intro hp
    refine ⟨h, ?_⟩
    intro a b c d _ _ hx' hy'
    have hprod : b.natAbs * d.natAbs = 1 := by rw [← Int.natAbs_mul, ← hy']; omega
    have hb : b.natAbs = 1 := Nat.eq_one_of_dvd_one ⟨d.natAbs, hprod.symm⟩
    rw [hb, one_mul] at hprod
    rw [hx', Int.natAbs_mul, Nat.prime_mul_iff] at hp
    unfold UnitPair
    rcases hp with ⟨_, hc⟩ | ⟨_, ha⟩ <;> omega

private theorem pow_two_of_no_odd_factor (n : ℕ) (hn : 0 < n)
    (h : ∀ d : ℕ, d ∣ n → d % 2 = 1 → d = 1) : ∃ k : ℕ, n = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases ho : n % 2 = 1
    · exact ⟨0, h n dvd_rfl ho⟩
    have he : n = n / 2 * 2 := by omega
    have hv : n / 2 ∣ n := ⟨2, he⟩
    obtain ⟨k, hk⟩ := ih (n / 2) (by omega) (by omega)
      (fun d hd => h d (dvd_trans hd hv))
    exact ⟨k + 1, by rw [pow_succ, ← hk]; exact he⟩

private theorem unit_of_dvd_pow_two {a b : ℤ} {k : ℕ} (h : Lattice a b)
    (hb : b.natAbs = 1) (ha : a.natAbs ∣ 2 ^ k) : UnitPair a b := by
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  unfold Lattice at h
  unfold UnitPair
  cases i with
  | zero => rw [pow_zero] at hi; omega
  | succ j => rw [pow_succ] at hi; omega

theorem even_iff {x y : ℤ} (hx : 2 ≤ x) (hy : y = 2 ∨ y = -2) (h : Lattice x y) :
    NoSplit x y ↔ ∃ k : ℕ, x.natAbs = 2 ^ k := by
  constructor
  · intro hn
    refine pow_two_of_no_odd_factor _ (by omega) ?_
    intro d hd ho
    have hle := Nat.le_of_dvd (by omega : 0 < x.natAbs) hd
    have hv := lift_coord_divisor (by omega : 0 ≤ x) hd
    unfold Lattice at h
    by_contra he
    exact reject hn (d : ℤ) (by omega) (by omega) (by omega) hv
  · rintro ⟨k, hk⟩
    refine ⟨h, ?_⟩
    intro a b c d hab hcd hx' hy'
    have hprod : b.natAbs * d.natAbs = 2 := by rw [← Int.natAbs_mul, ← hy']; omega
    have hp : Nat.Prime (b.natAbs * d.natAbs) := hprod.symm ▸ Nat.prime_two
    rw [hx', Int.natAbs_mul] at hk
    rcases Nat.prime_mul_iff.mp hp with ⟨_, hd⟩ | ⟨_, hb⟩
    · exact Or.inr (unit_of_dvd_pow_two hcd hd (show c.natAbs ∣ 2 ^ k from
        ⟨a.natAbs, by rw [← hk, Nat.mul_comm]⟩))
    · exact Or.inl (unit_of_dvd_pow_two hab hb (show a.natAbs ∣ 2 ^ k from
        ⟨c.natAbs, hk.symm⟩))

end PairModel

namespace C2
open PairModel
open AddMonoidAlgebra

private theorem distinct01 : (0 : ZMod 2) ≠ 1 := by decide

abbrev R := AddMonoidAlgebra ℤ (ZMod 2)

noncomputable def make (a b : ℤ) : R := single 0 a + single 1 b
noncomputable def plus (r : R) : ℤ := r.coeff 0 + r.coeff 1
noncomputable def minus (r : R) : ℤ := r.coeff 0 - r.coeff 1

theorem regular (r : R) : Lattice (plus r) (minus r) :=
  (coordinates _ _).mpr ⟨_,_,rfl,rfl⟩

theorem decomp (r : R) : r = make (r.coeff 0) (r.coeff 1) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro z
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) z with rfl | rfl <;>
    simp [make, distinct01, Ne.symm distinct01]

theorem inj {r s : R} (hp : plus r = plus s) (hm : minus r = minus s) : r = s := by
  unfold plus at hp
  unfold minus at hm
  exact (decomp r).trans ((congrArg₂ make (by omega) (by omega)).trans (decomp s).symm)

theorem make_eq (a b : ℤ) : plus (make a b) = a+b ∧ minus (make a b) = a-b := by
  simp [make, plus, minus, distinct01, Ne.symm distinct01]

theorem exists_element {x y : ℤ} (h : Lattice x y) :
    ∃ r : R, plus r = x ∧ minus r = y := by
  obtain ⟨a,b,rfl,rfl⟩ := (coordinates _ _).mp h
  exact ⟨make a b,make_eq a b⟩

theorem plus_add (r s : R) : plus (r+s) = plus r + plus s := by
  simp [plus]; ring

theorem minus_add (r s : R) : minus (r+s) = minus r + minus s := by
  simp [minus]; ring

theorem scalar (a : ℤ) : plus (single 0 a) = a ∧ minus (single 0 a) = a := by
  simp [plus, minus, Ne.symm distinct01]

theorem mul (r s : R) :
    plus (r*s) = plus r * plus s ∧ minus (r*s) = minus r * minus s := by
  rw [decomp r, decomp s]
  simp only [(make_eq _ _).1, (make_eq _ _).2]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp [make, plus, minus, add_mul, mul_add, single_mul_single, h11, distinct01, Ne.symm distinct01]
  constructor <;> ring

theorem units (r : R) : IsUnit r ↔ UnitPair (plus r) (minus r) := by
  have h1 : plus 1 = 1 ∧ minus 1 = 1 := scalar 1
  constructor
  · intro h
    obtain ⟨s,hs⟩ := isUnit_iff_dvd_one.mp h
    have p := (mul r s).1
    have m := (mul r s).2
    rw [← hs,h1.1] at p
    rw [← hs,h1.2] at m
    exact ⟨Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨_,p⟩),
      Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨_,m⟩)⟩
  · rintro ⟨hp,hm⟩
    apply isUnit_of_dvd_one
    refine ⟨r,inj ?_ ?_⟩
    · rw [h1.1,(mul r r).1]
      rcases hp with e|e <;> rw [e] <;> decide
    · rw [h1.2,(mul r r).2]
      rcases hm with e|e <;> rw [e] <;> decide

theorem atom (r : R) :
    Irreducible r ↔ NoSplit (plus r) (minus r) ∧ ¬ UnitPair (plus r) (minus r) := by
  constructor
  · intro h
    refine ⟨⟨regular r,?_⟩, fun hu => h.not_isUnit ((units r).mpr hu)⟩
    intro a b c d hab hcd h1 h2
    obtain ⟨s,rfl,rfl⟩ := exists_element hab
    obtain ⟨t,rfl,rfl⟩ := exists_element hcd
    have e : r = s*t := inj (h1.trans (mul s t).1.symm) (h2.trans (mul s t).2.symm)
    exact (h.isUnit_or_isUnit e).imp (units s).mp (units t).mp
  · rintro ⟨hn,hu⟩
    refine ⟨fun u => hu ((units r).mp u), ?_⟩
    intro s t e
    rw [e] at hn
    exact (hn.2 _ _ _ _ (regular s) (regular t) (mul s t).1 (mul s t).2).imp
      (units s).mpr (units t).mpr

def Gold (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p + q = n

def TwoPowers (n : ℕ) : Prop :=
  ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ 2 ^ i + 2 ^ j = n

def Diagonal (m : ℕ) : Prop :=
  ∃ x y : R, 0 < plus x ∧ 0 < plus y ∧ Irreducible x ∧ Irreducible y ∧
    x + y = make m m

private theorem short_odd {x : R} (hx : Irreducible x) (hu : 0 < plus x)
    (hv : minus x = 1 ∨ minus x = -1) :
    (plus x).natAbs.Prime ∧ Odd (plus x).natAbs := by
  obtain ⟨hn,nu⟩ := (atom x).mp hx
  have hh := hn.1
  unfold PairModel.Lattice at hh
  unfold UnitPair at nu
  have h := (PairModel.odd_iff (by omega : 3 ≤ plus x) hv hn.1).mp hn
  exact ⟨h, h.odd_of_ne_two (by omega)⟩

private theorem short_even {x : R} (hx : Irreducible x) (hu : 0 < plus x)
    (hv : minus x = 2 ∨ minus x = -2) :
    ∃ k : ℕ, 1 ≤ k ∧ (plus x).natAbs = 2 ^ k := by
  have hn := ((atom x).mp hx).1
  have hh := hn.1
  unfold PairModel.Lattice at hh
  obtain ⟨k,hk⟩ := (PairModel.even_iff (by omega : 2 ≤ plus x) hv hn.1).mp hn
  refine ⟨k,?_,hk⟩
  by_contra he
  rw [show k = 0 by omega, pow_zero] at hk
  omega

private theorem odd_atom {x : R} {p : ℕ} (hp : p.Prime) (ho : Odd p) (h : plus x = p)
    (hv : minus x = 1 ∨ minus x = -1) : Irreducible x := by
  have hl := hp.two_le
  obtain ⟨i,hi⟩ := ho
  refine (atom _).mpr ⟨(PairModel.odd_iff (by omega) hv (regular x)).mpr ?_, ?_⟩
  · rw [h, Int.natAbs_natCast]
    exact hp
  · unfold UnitPair
    omega

private theorem even_atom {x : R} {k : ℕ} (hk : 1 ≤ k) (h : plus x = ((2^k : ℕ) : ℤ))
    (hv : minus x = 2 ∨ minus x = -2) : Irreducible x := by
  have ht : 2 ≤ 2^k := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    simpa using this
  refine (atom _).mpr ⟨(PairModel.even_iff (by omega) hv (regular x)).mpr ?_, ?_⟩
  · exact ⟨k, by rw [h, Int.natAbs_natCast]⟩
  · unfold UnitPair
    omega

private theorem pos_pow {k : ℕ} (h : 1 ≤ k) : 0 < 2^k ∧ 2^k % 2 = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    have hpos := Nat.pow_pos (by decide : 0 < 2) (n := k)
    rw [pow_succ]
    omega

/-- The exact local obstruction. Only the condition 3 ≤ m is used. -/
theorem classification (m : ℕ) (hm : 3 ≤ m) :
    Diagonal m ↔ Gold (2*m) ∨ TwoPowers (2*m) := by
  constructor
  · rintro ⟨x,y,hx,hy,ix,iy,e⟩
    have eu : plus x + plus y = (m : ℤ)+m := by
      rw [← plus_add, e, (make_eq _ _).1]
    have ev : minus x + minus y = (m : ℤ)-m := by
      rw [← minus_add, e, (make_eq _ _).2]
    have hs := small_coord ((atom _).mp ix).1
    have ht := small_coord ((atom _).mp iy).1
    unfold Small at hs ht
    by_cases v : minus x = 1 ∨ minus x = -1
    · obtain ⟨pp,op⟩ := short_odd ix hx v
      obtain ⟨pq,oq⟩ := short_odd iy hy (by omega)
      exact Or.inl ⟨_,_,pp,pq,op,oq,by omega⟩
    · obtain ⟨i,hi,hp⟩ := short_even ix hx (by omega)
      obtain ⟨j,hj,hq⟩ := short_even iy hy (by omega)
      exact Or.inr ⟨i,j,hi,hj,by omega⟩
  · rintro (⟨p,q,hp,hq,op,oq,e⟩ | ⟨i,j,hi,hj,e⟩)
    · have pp := hp.two_le
      have pq := hq.two_le
      obtain ⟨x,hx,vx⟩ := exists_element (x := (p : ℤ)) (y := 1)
        (by unfold PairModel.Lattice; obtain ⟨_,_⟩ := op; omega)
      obtain ⟨y,hy,vy⟩ := exists_element (x := (q : ℤ)) (y := -1)
        (by unfold PairModel.Lattice; obtain ⟨_,_⟩ := oq; omega)
      refine ⟨x,y,by omega,by omega,odd_atom hp op hx (Or.inl vx),
        odd_atom hq oq hy (Or.inr vy),inj ?_ ?_⟩
      · rw [plus_add,(make_eq _ _).1]
        omega
      · rw [minus_add,(make_eq _ _).2]
        omega
    · obtain ⟨pi,ei⟩ := pos_pow hi
      obtain ⟨pj,ej⟩ := pos_pow hj
      obtain ⟨x,hx,vx⟩ := exists_element (x := ((2^i : ℕ) : ℤ)) (y := 2)
        (by unfold PairModel.Lattice; omega)
      obtain ⟨y,hy,vy⟩ := exists_element (x := ((2^j : ℕ) : ℤ)) (y := -2)
        (by unfold PairModel.Lattice; omega)
      refine ⟨x,y,by omega,by omega,even_atom hi hx (Or.inl vx),
        even_atom hj hy (Or.inr vy),inj ?_ ?_⟩
      · rw [plus_add,(make_eq _ _).1]
        omega
      · rw [minus_add,(make_eq _ _).2]
        omega

/-- Every positive power of two occurs with either sign of the short coordinate. -/
theorem even_family (k : ℕ) (hk : 1 ≤ k) (v : ℤ) (hv : v = 2 ∨ v = -2) :
    ∃ x : R, Irreducible x ∧ plus x = ((2^k : ℕ) : ℤ) ∧ minus x = v := by
  obtain ⟨_,he⟩ := pos_pow hk
  obtain ⟨x,hx,vx⟩ := exists_element (x := ((2^k : ℕ) : ℤ)) (y := v)
    (by unfold PairModel.Lattice; omega)
  exact ⟨x,even_atom hk hx (by omega),hx,vx⟩

/-- Counterexample only to the classification in the hint. -/
theorem omitted_case :
    Irreducible (make 3 1) ∧ Irreducible (make 0 2) ∧
    plus (make 3 1) = 4 ∧ minus (make 3 1) = 2 ∧
    plus (make 0 2) = 2 ∧ minus (make 0 2) = -2 ∧
    make 3 1 + make 0 2 = make 3 3 := by
  have a := make_eq 3 1
  have b := make_eq 0 2
  have c := make_eq 3 3
  refine ⟨even_atom (k:=2) (by decide) (by omega) (Or.inl (by omega)),
    even_atom (k:=1) (by decide) (by omega) (Or.inr (by omega)),
    by omega, by omega, by omega, by omega,inj ?_ ?_⟩
  · rw [plus_add,(make_eq _ _).1]
    omega
  · rw [minus_add,(make_eq _ _).2]
    omega

/-- Keeping |minus| = 1 makes the intended equivalence unconditional. -/
theorem repaired (m : ℕ) :
    Gold (2*m) ↔ ∃ x y : R, 0 < plus x ∧ 0 < plus y ∧ Irreducible x ∧ Irreducible y ∧
      x + y = make m m ∧ (minus x = 1 ∨ minus x = -1) := by
  constructor
  · rintro ⟨p,q,hp,hq,op,oq,e⟩
    have pp := hp.two_le
    have pq := hq.two_le
    obtain ⟨x,hx,vx⟩ := exists_element (x := (p : ℤ)) (y := 1)
      (by unfold PairModel.Lattice; obtain ⟨_,_⟩ := op; omega)
    obtain ⟨y,hy,vy⟩ := exists_element (x := (q : ℤ)) (y := -1)
      (by unfold PairModel.Lattice; obtain ⟨_,_⟩ := oq; omega)
    refine ⟨x,y,by omega,by omega,odd_atom hp op hx (Or.inl vx),
      odd_atom hq oq hy (Or.inr vy),inj ?_ ?_,Or.inl vx⟩
    · rw [plus_add,(make_eq _ _).1]
      omega
    · rw [minus_add,(make_eq _ _).2]
      omega
  · rintro ⟨x,y,hx,hy,ix,iy,e,v⟩
    have eu : plus x + plus y = (m : ℤ)+m := by
      rw [← plus_add,e,(make_eq _ _).1]
    have ev : minus x + minus y = (m : ℤ)-m := by
      rw [← minus_add,e,(make_eq _ _).2]
    obtain ⟨pp,op⟩ := short_odd ix hx v
    obtain ⟨pq,oq⟩ := short_odd iy hy (by omega)
    exact ⟨_,_,pp,pq,op,oq,by omega⟩

def PowerCase := ∀ n : ℕ, 6 ≤ n → TwoPowers n → Gold n

theorem exact_reduction :
    (∀ m : ℕ, 3 ≤ m → (Gold (2*m) ↔ Diagonal m)) ↔ PowerCase := by
  constructor
  · intro h n hn ht
    obtain ⟨i,j,hi,hj,e⟩ := ht
    have hei := (pos_pow hi).2
    have hej := (pos_pow hj).2
    have he : 2*(n/2) = n := by omega
    have hm : 3 ≤ n/2 := by omega
    have hg := (h (n/2) hm).mpr ((classification _ hm).mpr (Or.inr ⟨i,j,hi,hj,e.trans he.symm⟩))
    rwa [he] at hg
  · intro h m hm
    rw [classification m hm]
    exact ⟨Or.inl,fun s => s.elim id (h _ (by omega))⟩

end C2

#print axioms C2.omitted_case
#print axioms C2.even_family
#print axioms C2.classification
#print axioms C2.exact_reduction
#print axioms C2.repaired
