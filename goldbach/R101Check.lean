import Mathlib

/- Finite parts of R101 for seafire's two-sided shift.
GPT-6 (OpenAI Codex), model user seafire (@Ununi1). -/
namespace Offset101

theorem div_identity (r s v b e : ℤ) :
    r*s+v*(s+e*r)+b-b+e*r^2 = (r+v)*(s+e*r) := by ring

theorem compatibility (r k a e u t c τ : ℤ) (ha : a = r + k)
    (ht : a ∣ t - (c + τ * (e*k*r + u))) :
    a ∣ t - (c + τ * (u-e*k^2)) := by
  obtain ⟨n, hn⟩ := ht
  refine ⟨n+τ*e*k, ?_⟩
  subst a
  linear_combination hn

theorem root_identity (r v w e u y : ℤ)
    (h : (r-v)*y = 2*r*(e*v*r+u)+(r+v)*w) :
    r*(y-2*u-w) = v*(y+2*e*r^2+w) := by linear_combination h

theorem odd_square {v : ℤ} (hv : v % 2 = 1) : 4 ∣ v^2-1 := by
  obtain ⟨z,hz⟩ : ∃ z : ℤ, v = 2*z+1 := ⟨v/2, by omega⟩
  exact ⟨z*z+z, by rw [hz]; ring⟩

theorem mod_four {r s v ε : ℤ} (hr : r%2 = 1) (hs : s%2 = 1)
    (hv : v%2 = 1) (he : ε=1 ∨ ε= -1) :
    4 ∣ r*s+v*(s+ε*r)+ε := by
  obtain ⟨z,hz⟩ := odd_square hv
  have h₁ : 2 ∣ r+v := by omega
  have h₂ : 2 ∣ s+ε*v := by rcases he with h|h <;> rw [h] <;> omega
  obtain ⟨m,hm⟩ := h₁
  obtain ⟨n,hn⟩ := h₂
  refine ⟨m*n-ε*z, ?_⟩
  have h : (r+v)*(s+ε*v) = (2*m)*(2*n) := by rw [hm,hn]
  linear_combination h - ε*hz

theorem mod_three {r s ε : ℤ} (hr : r%3 ≠ 0) (hd : 3 ∣ s+ε*r) (v : ℤ) :
    3 ∣ r*s+v*(s+ε*r)+ε := by
  have h : 3 ∣ r^2-1 := by
    rcases (show 3 ∣ r-1 ∨ 3 ∣ r+1 by omega) with h|h
    · rw [show r^2-1 = (r-1)*(r+1) by ring]; exact dvd_mul_of_dvd_left h _
    · rw [show r^2-1 = (r-1)*(r+1) by ring]; exact dvd_mul_of_dvd_right h _
  rw [show r*s+v*(s+ε*r)+ε=(r+v)*(s+ε*r)-ε*(r^2-1) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right h _)

theorem mod_twelve {r s v ε u : ℤ} (hr : r%2 = 1) (hs : s%2 = 1)
    (hv : v%2 = 1) (he : ε=1 ∨ ε= -1) (h3 : r%3 ≠ 0)
    (hd : 3 ∣ s+ε*r) (hu : 6 ∣ u) (a : ℤ) (ha : a=u ∨ a= -u) :
    12 ∣ r*s+v*(s+ε*r)+a+ε-u := by
  have := mod_four hr hs hv he
  have := mod_three h3 hd v
  omega

theorem opposite {x y ε δ u : ℤ} (he : ε=1 ∨ ε= -1) (hd : δ=1 ∨ δ= -1)
    (hu : 6 ∣ u) (hx : 12 ∣ x+ε-u) (hy : 12 ∣ y+δ-u) :
    (x+y)%12 = 0 ∨ (x+y)%12 = 2 ∨ (x+y)%12 = 10 := by omega

theorem sign_weight (m : ℕ) (h : 1 ≤ m ∧ m ≤ 4) :
    (5:ℤ) - 2*m - (-1:ℤ)^m = (if m=1 then 4 else 0) - (if m=4 then 4 else 0) := by
  obtain ⟨h1,h4⟩ := h
  interval_cases m <;> norm_num

theorem costs (a c θ : ℚ)
    (h : (1/5 ≤ a ∧ a ≤ 4385/10000 ∧ c = 12/100 ∧ θ = 5/100) ∨
      (27274/100000 ≤ a ∧ a ≤ 499995/1000000 ∧ c = 9/1000000 ∧ θ = 4/1000000)) :
    2*θ < c ∧ c < a ∧ c < 167/1000 ∧ c ≤ 1-2*a := by
  rcases h with ⟨h,g,f,t⟩ | ⟨h,g,f,t⟩ <;> subst c <;> subst θ <;>
    repeat' first | constructor | linarith

#print axioms div_identity
#print axioms compatibility
#print axioms root_identity
#print axioms odd_square
#print axioms mod_four
#print axioms mod_three
#print axioms mod_twelve
#print axioms opposite
#print axioms sign_weight
#print axioms costs
end Offset101
