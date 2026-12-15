import Mathlib.Data.Int.NatPrime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Field.Rat

/- GPT-6 for seafire (@Ununi1), originator of the two-sided offset method.
   Algebra for the long-divisor representation in R104. -/
namespace LateShift104

theorem offset (r s e k u : ℤ) :
    r*s + (5*k*(s+e*r)+u) + e*(5*k)^2-u = (r+5*k)*(s+5*e*k) := by ring

theorem quadratic (n m a r d e : ℤ) (h : n-r*(d-e*r)=m*a) :
    (d-2*e*r)^2-(d^2-4*e*n) = 4*e*m*a := by
  rw [mul_assoc (4*e) m a, ← h]
  ring

theorem collision (n m a b r t d e : ℤ)
    (ha : n-r*(d-e*r)=m*a) (hb : n-t*(d-e*t)=m*b) :
    (t-r)*(d-e*(r+t)) = m*(a-b) := by
  rw [mul_sub m, ← ha, ← hb]
  ring

theorem prime_unique (n m a b r t d e : ℤ) (hm : Prime m)
    (h1 : -m < t-r) (h2 : t-r < m)
    (h3 : 0 < d-e*(r+t)) (h4 : d-e*(r+t) < m)
    (ha : n-r*(d-e*r)=m*a) (hb : n-t*(d-e*t)=m*b) : t = r := by
  have h := collision n m a b r t d e ha hb
  rcases hm.dvd_or_dvd (show m ∣ (t-r)*(d-e*(r+t)) from ⟨a-b,h⟩) with ht|ht
  · rcases lt_trichotomy t r with hlt|he|hgt
    · obtain ⟨j,hj⟩ := ht
      have hneg : m ∣ -(t-r) := ⟨-j, by rw [hj,mul_neg]⟩
      have := Int.le_of_dvd (by omega : 0 < -(t-r)) hneg
      omega
    · exact he
    · have := Int.le_of_dvd (by omega : 0 < t-r) ht
      omega
  · have := Int.le_of_dvd h3 ht
    omega

theorem switched_weight {K : Type} [Field K] [CharZero K] (x y : K)
    (hx : x ≠ 0) (hy : 1-x ≠ 0) :
    8*x*y*(1-(1-1/(8*x*(1-x)))) = 1 + (x+y-1)/(1-x) := by
  field_simp
  ring

theorem prime_weight {K : Type} [Field K] (y : K) :
    2*(3-2*y)*y = 2+2*(1-y)*(2*y-1) := by ring

theorem two_steps (n m a b r t d f e g k l c : ℤ)
    (ha : n-r*(d-e*r)=m*a) (hb : n-t*(f-g*t)=m*b)
    (hc : c=k*d-l*f) :
    (k*t-l*r)*n + r*t*(k*e*r-l*g*t-c) = m*(k*t*a-l*r*b) := by
  calc
    _ = k*t*(n-r*(d-e*r))-l*r*(n-t*(f-g*t)) := by rw [hc]; ring
    _ = _ := by rw [ha,hb]; ring

theorem no_zero (n r t s y k l : ℤ)
    (hr : Prime r) (hrn : ¬ r ∣ n) (hrk : ¬ r ∣ k)
    (ht : r ∣ t → t=r) (hkl : r ∣ k-l → k=l)
    (h : k*t*(n-r*s)-l*r*(n-t*y)=0) : r=t ∧ k=l ∧ s=y := by
  have h0 := sub_eq_zero.mp h
  have hd : r ∣ k*t*(n-r*s) := by
    rw [h0]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ht' : r ∣ t := by
    rcases hr.dvd_or_dvd hd with hm|hm
    · exact (hr.dvd_or_dvd hm).resolve_left hrk
    · obtain ⟨j,hj⟩ := hm
      exact False.elim (hrn ⟨j+s,by rw [mul_add]; omega⟩)
  have he := ht ht'
  subst t
  have hc : k*(n-r*s) = l*(n-r*y) := by
    apply mul_left_cancel₀ hr.ne_zero
    linear_combination h
  have hd' : r ∣ (k-l)*n := by
    exact ⟨k*s-l*y,by linear_combination hc⟩
  have hl := hkl ((hr.dvd_or_dvd hd').resolve_right hrn)
  subst l
  have hk : k ≠ 0 := fun h => hrk (by rw [h]; exact dvd_zero _)
  have hy := mul_left_cancel₀ hk hc
  exact ⟨rfl,rfl,mul_left_cancel₀ hr.ne_zero (by omega)⟩

#print axioms two_steps
#print axioms no_zero
#print axioms offset
#print axioms quadratic
#print axioms collision
#print axioms prime_unique
#print axioms switched_weight
#print axioms prime_weight
end LateShift104
