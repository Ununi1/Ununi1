import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Basic

/- R105 finite identities for the reflected paired sieve.
GPT-6 (OpenAI Codex). Model user seafire (@Ununi1).
The entries of the list are prime-factor logarithms, with multiplicity.
Analytic estimates and the passage from arithmetic to lists are on paper. -/

noncomputable section
namespace R105

def delta (a : ℝ) (t : ℝ) : ℝ :=
  (1-2*t)^2 + a*((1-2*t)^2-(1-2*t)^4)

def left (a : ℝ) (t : ℝ) : ℝ :=
  if t ≤ 1/2 then delta a t else 0

def diff : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], F, t => F t
  | u::us, F, t => diff us F t - diff us F (t+u)

theorem reflect (x y : ℝ) :
    (1-x)*(1+y) + (1-y)*(1+x) = 2 - 2*x*y := by ring

theorem left_pair (a t : ℝ) :
    left a t + left a (1-t) = delta a t := by
  rcases lt_trichotomy t (1/2) with h | h | h
  · rw [left, left, ite_eq_left h.le, ite_eq_right (by linarith), add_zero]
  · rw [h]; norm_num [left, delta]
  · rw [left, left, ite_eq_right h.not_ge, ite_eq_left (by linarith), zero_add]
    unfold delta
    ring

theorem diff_add (us : List ℝ) (F G : ℝ → ℝ) (t : ℝ) :
    diff us F t + diff us G t = diff us (fun x => F x + G x) t := by
  induction us generalizing t with
  | nil => rfl
  | cons u us ih =>
    simp only [diff, ← ih t, ← ih (t+u)]
    ring

theorem reverse_diff (us : List ℝ) (F : ℝ → ℝ) (c t : ℝ) :
    diff us (fun x => F (c-x)) t =
      (-1:ℝ)^us.length * diff us F (c-t-us.sum) := by
  induction us generalizing t with
  | nil => simp [diff]
  | cons u us ih =>
    rw [diff, ih t, ih (t+u), List.length_cons, List.sum_cons, pow_succ, diff]
    rw [show c-t-(u+us.sum)+u = c-t-us.sum by ring,
        show c-t-(u+us.sum) = c-(t+u)-us.sum by ring]
    ring

theorem pair_diff (us : List ℝ) (a t : ℝ) (he : Even us.length) :
    diff us (left a) t + diff us (left a) (1-t-us.sum) =
    diff us (delta a) t := by
  have hr := reverse_diff us (left a) 1 t
  rw [he.neg_one_pow, one_mul] at hr
  rw [← hr, diff_add]
  exact congrArg (fun F => diff us F t) (funext (left_pair a))

theorem small_diff (us : List ℝ) (a t : ℝ) (h : ∀ x ∈ us, 0 ≤ x)
    (ht : t + us.sum ≤ 1/2) :
    diff us (left a) t = diff us (delta a) t := by
  induction us generalizing t with
  | nil =>
    simp only [List.sum_nil, add_zero] at ht
    simp only [diff, left, ite_eq_left ht]
  | cons u us ih =>
    have hu := h u (by simp)
    have h' : ∀ x ∈ us, 0 ≤ x := fun x hx => h x (List.mem_cons_of_mem u hx)
    rw [List.sum_cons] at ht
    rw [diff, diff, ih t h' (by linarith), ih (t+u) h' (by linarith)]

theorem none_large (us : List ℝ) (a : ℝ) (he : Even us.length) (hs : us.sum = 1) :
    diff us (left a) 0 = diff us (delta a) 0 / 2 := by
  have hp := pair_diff us a 0 he
  rw [hs,sub_zero,sub_self] at hp
  linarith

theorem one_large (us : List ℝ) (a v : ℝ) (he : Even us.length)
    (hs : us.sum + v = 1) :
    diff us (left a) 0 + diff us (left a) v = diff us (delta a) 0 := by
  have hp := pair_diff us a 0 he
  rw [show 1-0-us.sum = v by linarith] at hp
  exact hp

theorem two_large (us : List ℝ) (a v w : ℝ) (he : Even us.length)
    (hs : us.sum + v + w = 1) (hv : 1/3 < v) (hw : 1/3 < w)
    (h : ∀ x ∈ us, 0 ≤ x) :
    diff us (left a) 0 + diff us (left a) v + diff us (left a) w =
    diff us (delta a) 0 + diff us (delta a) v := by
  have hp := pair_diff us a v he
  rw [show 1-v-us.sum = w by linarith] at hp
  rw [small_diff us a 0 h (by linarith), add_assoc, hp]

theorem order_two (u v t : ℝ) :
    diff [u,v] (delta 0) t = 8*u*v := by
  simp only [diff, delta]
  ring

set_option maxHeartbeats 2000000 in
theorem order_four (a u v w z t : ℝ) :
    diff [u,v,w,z] (delta a) t = -384*a*u*v*w*z := by
  simp only [diff, delta]
  ring

theorem order_five (a : ℝ) (us : List ℝ) (h : 5 ≤ us.length) (t : ℝ) :
    diff us (delta a) t = 0 := by
  induction us generalizing t with
  | nil => simp at h
  | cons u us ih =>
    by_cases hs : 5 ≤ us.length
    · rw [diff, ih hs, ih hs, sub_zero]
    · have hh : us.length = 4 := by simp only [List.length_cons] at h; omega
      match us with
      | [] | [_] | [_,_] | [_,_,_] => simp at hh
      | [v,w,z,r] => rw [diff, order_four, order_four, sub_self]
      | _::_::_::_::_::_ => simp at hh

end R105
#print axioms R105.reflect
#print axioms R105.none_large
#print axioms R105.one_large
#print axioms R105.two_large
#print axioms R105.order_two
#print axioms R105.order_four
#print axioms R105.order_five