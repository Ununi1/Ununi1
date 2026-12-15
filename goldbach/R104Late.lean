import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

/- GPT-6 (OpenAI Codex), user seafire (@Ununi1), originator of the two-sided offset method.
   Finite counting identities for the late band. -/
namespace Late104
open Finset

def mid (n : ℕ) := Icc ((n+2)/3) (2*n/3)
def rough (n z : ℕ) := (mid n).filter fun u => u.Coprime n ∧ z < (u*(n-u)).minFac
def late (n z : ℕ) := (mid n).filter fun u => u.Coprime n ∧ z < (u*(n-u)).minFac ∧
    (u*(n-u)).minFac ≤ n.sqrt
def rows (n z : ℕ) := (rough n z).filter fun u => ¬u.Prime
def B (n z : ℕ) := (rows n z).filter fun u => (n-u).Prime
def C (n z : ℕ) := (rows n z).filter fun u => ¬(n-u).Prime

theorem bounds {n u : ℕ} (hn : 64 ≤ n) (hu : u ∈ mid n) :
    u < n ∧ n-u < n ∧ n.sqrt < u ∧ n.sqrt < n-u := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hu
  have aux : 3*n.sqrt < n := by
    have hs : n.sqrt*n.sqrt ≤ n := Nat.sqrt_le n
    by_contra! h
    have hh : 21 ≤ n.sqrt := by omega
    have hp : 4*n.sqrt ≤ n.sqrt*n.sqrt := Nat.mul_le_mul_right _ (by omega)
    omega
  omega

theorem reflect {n z u : ℕ} (hn : 64 ≤ n) (hu : u ∈ rough n z) : n-u ∈ rough n z := by
  obtain ⟨hw,hc,hf⟩ := mem_filter.mp hu
  have h := (bounds hn hw).1.le
  apply mem_filter.mpr
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a,b⟩ := mem_Icc.mp hw
    apply mem_Icc.mpr
    omega
  · apply Nat.Coprime.symm
    rw [← Nat.coprime_sub_self_left (show n-u ≤ n by omega), Nat.sub_sub_self h]
    exact (Nat.coprime_sub_self_right h).mpr hc
  · rwa [Nat.sub_sub_self h, Nat.mul_comm]

theorem semiprime {n z a : ℕ} (ha : 1 < a) (han : a ≤ n) (hzn : n < (z+1)^3)
    (hfac : z < a.minFac) (hp : ¬a.Prime) :
    a.minFac.Prime ∧ (a/a.minFac).Prime ∧ a.minFac ≤ a/a.minFac ∧
    a.minFac ≤ n.sqrt ∧ a.minFac * (a/a.minFac) = a := by
  have hA : a ≠ 1 := by omega
  have h1 := Nat.minFac_prime hA
  have h2 : a.minFac ≤ a/a.minFac := Nat.minFac_le_div (by omega) hp
  have h3 : a.minFac * (a/a.minFac) = a := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  refine ⟨h1, ?_, h2, Nat.le_sqrt.mpr ?_, h3⟩
  · let t := a/a.minFac
    have ht : 2 ≤ t := le_trans h1.two_le h2
    have ht0 : 0 < t := by omega
    have ht1 : t ≠ 1 := by omega
    have hd : t ∣ a := ⟨a.minFac, by rw [Nat.mul_comm]; exact h3.symm⟩
    have h4 : a.minFac ≤ t.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime ht1).two_le (dvd_trans (Nat.minFac_dvd _) hd)
    change t.Prime
    by_contra hp'
    have h5 := Nat.minFac_le_div ht0 hp'
    have h6 : t.minFac*(t/t.minFac) = t := Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have h7 : (z+1)^3 ≤ a := by
      calc
        _ = (z+1)*((z+1)*(z+1)) := by rw [pow_succ,sq,Nat.mul_comm]
        _ ≤ a.minFac*(t.minFac*(t/t.minFac)) := by
          exact Nat.mul_le_mul hfac (Nat.mul_le_mul (le_trans hfac h4) (by omega))
        _ = a := by rw [h6]; exact h3
    omega
  · exact (Nat.mul_le_mul_left a.minFac h2).trans (h3.le.trans han)

theorem rough_left {n z u : ℕ} (hn : 64 ≤ n) (hu : u ∈ rough n z) :
    z < u.minFac := by
  obtain ⟨hw,_,hf⟩ := mem_filter.mp hu
  have h := bounds hn hw
  have hs : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  exact lt_of_lt_of_le hf (Nat.minFac_le_of_dvd
    (Nat.minFac_prime (show u ≠ 1 by omega)).two_le
    (dvd_mul_of_dvd_left (Nat.minFac_dvd _) _))

theorem rows_semiprime {n z u : ℕ} (hn : 64 ≤ n) (hzn : n < (z+1)^3)
    (hu : u ∈ rows n z) :
    u.minFac.Prime ∧ (u/u.minFac).Prime ∧ u.minFac ≤ u/u.minFac ∧
    u.minFac ≤ n.sqrt ∧ u.minFac * (u/u.minFac) = u := by
  obtain ⟨hw,hp⟩ := mem_filter.mp hu
  have h := bounds hn (mem_filter.mp hw).1
  have hs : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  exact semiprime (by omega) h.1.le hzn (rough_left hn hw) hp

theorem row_late {n z u : ℕ} (hn : 64 ≤ n) (hzn : n < (z+1)^3)
    (hu : u ∈ rows n z) : u ∈ late n z := by
  have h := rows_semiprime hn hzn hu
  obtain ⟨hw,hc,hf⟩ := mem_filter.mp (mem_filter.mp hu).1
  exact mem_filter.mpr ⟨hw,hc,hf,le_trans (Nat.minFac_le_of_dvd h.1.two_le
    (dvd_mul_of_dvd_left (Nat.minFac_dvd _) _)) h.2.2.2.1⟩

theorem flip_late {n z u : ℕ} (hn : 64 ≤ n) (hu : u ∈ late n z) :
    n-u ∈ late n z := by
  obtain ⟨hw,hc,hf,hs⟩ := mem_filter.mp hu
  obtain ⟨hw',hc',hf'⟩ := mem_filter.mp (reflect hn (u:=u) (z:=z)
    (mem_filter.mpr ⟨hw,hc,hf⟩))
  exact mem_filter.mpr ⟨hw',hc',hf',by rwa [Nat.sub_sub_self (bounds hn hw).1.le, Nat.mul_comm]⟩

theorem no_pp {n z u : ℕ} (hn : 64 ≤ n) (hu : u ∈ late n z) (hp : u.Prime) :
    ¬ (n-u).Prime := by
  intro hq
  obtain ⟨hw,_,_,hs⟩ := mem_filter.mp hu
  have h := bounds hn hw
  have hs' : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hge : 2*2 ≤ u*(n-u) := Nat.mul_le_mul hp.two_le hq.two_le
  have hf := Nat.minFac_prime (show u*(n-u) ≠ 1 by omega)
  rcases hf.dvd_mul.mp (Nat.minFac_dvd _) with hd|hd
  · have hb := (Nat.dvd_prime hp).mp hd
    have := hf.two_le
    omega
  · have hb := (Nat.dvd_prime hq).mp hd
    have := hf.two_le
    omega

theorem mass {n z : ℕ} (hn : 64 ≤ n) (hzn : n < (z+1)^3) :
    (late n z).card = 2 * (B n z).card + (C n z).card := by
  let lp := (late n z).filter Nat.Prime
  have hno : (late n z).filter (fun u => ¬u.Prime) = rows n z := by
    ext u
    constructor
    · intro hu
      obtain ⟨hw,hp⟩ := mem_filter.mp hu
      obtain ⟨hm,hc,hf,_⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hc,hf⟩,hp⟩
    · intro hu
      exact mem_filter.mpr ⟨row_late hn hzn hu,(mem_filter.mp hu).2⟩
  have hflip : lp.card = (B n z).card := by
    refine card_bij (fun u _ => n-u) ?_ ?_ ?_
    · intro u hu
      obtain ⟨hl,hp⟩ := mem_filter.mp hu
      obtain ⟨hw,hc,hf,_⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨reflect hn (mem_filter.mpr ⟨hw,hc,hf⟩),
        no_pp hn hl hp⟩,by rwa [Nat.sub_sub_self (bounds hn hw).1.le]⟩
    · intro u hu v hv he
      have hu' := (bounds hn (mem_filter.mp (mem_filter.mp hu).1).1).1
      have hv' := (bounds hn (mem_filter.mp (mem_filter.mp hv).1).1).1
      omega
    · intro u hu
      obtain ⟨hr,hp⟩ := mem_filter.mp hu
      have hl := row_late hn hzn hr
      exact ⟨n-u,mem_filter.mpr ⟨flip_late hn hl,hp⟩,
        Nat.sub_sub_self (bounds hn (mem_filter.mp hl).1).1.le⟩
  have h1 : lp.card + (rows n z).card = (late n z).card := by
    rw [← hno]
    exact card_filter_add_card_filter_not Nat.Prime
  have h2 : (B n z).card + (C n z).card = (rows n z).card :=
    card_filter_add_card_filter_not (fun u => (n-u).Prime)
  omega

theorem greater_square :
    (212+2)/3 ≤ (91:ℕ) ∧ 91 ≤ (2*212:ℕ)/3 ∧ Nat.Coprime 91 212 ∧
    (91*(212-91):ℕ).minFac = 7 ∧ (7:ℕ)^2 ≤ 212 ∧ 212 < (7:ℕ)^3 ∧
    212 - (91:ℕ) = 11^2 ∧ Nat.Prime 11 ∧
    (7:ℕ)^2 ≠ 91 ∧ (7:ℕ)^2 ≠ 212-91 := by decide +kernel

def squareSide (n z : ℕ) := (late n z).filter fun u =>
    Nat.sqrt u ^ 2 = u ∨ Nat.sqrt (n-u) ^ 2 = n-u

theorem squares {n z : ℕ} (hn : 64 ≤ n) :
    (squareSide n z).card ≤ 2 * n.sqrt := by
  let Q := Icc 1 n.sqrt
  have aux {u : ℕ} (hu : 1 ≤ u) (hu' : u ≤ n) : u.sqrt ∈ Q := by
    exact mem_Icc.mpr ⟨Nat.le_sqrt.mpr (by omega),Nat.sqrt_le_sqrt hu'⟩
  have h : squareSide n z ⊆ Q.image (fun p => p^2) ∪ Q.image (fun p => n-p^2) := by
    intro u hu
    obtain ⟨hl,hs⟩ := mem_filter.mp hu
    have hw := bounds hn (mem_filter.mp hl).1
    apply mem_union.mpr
    rcases hs with hs|hs
    · exact Or.inl (mem_image.mpr ⟨u.sqrt,aux (by omega) hw.1.le,hs⟩)
    · exact Or.inr (mem_image.mpr ⟨(n-u).sqrt,aux (by omega) hw.2.1.le,
        by rw [hs,Nat.sub_sub_self hw.1.le]⟩)
  have hQ : Q.card = n.sqrt := by simp [Q]
  exact (card_le_card h).trans ((card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans (by rw [hQ,two_mul])))

#print axioms rows_semiprime
#print axioms mass
#print axioms greater_square
#print axioms squares
end Late104
