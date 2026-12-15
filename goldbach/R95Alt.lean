import Mathlib

/- GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
Finite test of two-sided and one-sided returns. A positive witness is also
given for the same anchor when the central window is omitted. -/

namespace Alt95
def n : ℕ := 5058484
def p : ℕ := 2517677
def q : ℕ := 691*3677
def ks : List ℕ := [29,31,37,41,43,47]
def shifts (k c d : ℕ) : List ℕ := [c*k*d,c*k*d+2*k^2,c*k*d-2*k^2]
def xs : List ℕ := ks.flatMap fun k => [1,3,5,15].flatMap fun c =>
  [3677-691,3677+691].flatMap fun t => (shifts k c t).flatMap fun D => [q-D,q+D]

def central (x : ℕ) := n < 3*x ∧ 3*x < 2*n
instance (x : ℕ) : Decidable (central x) := by unfold central; infer_instance

def certified : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: l, a :: t => decide (¬central x ∨
      (1 < a ∧ ((a < x ∧ a ∣ x) ∨ (a < n-x ∧ a ∣ n-x)))) && certified l t
  | _, _ => false

theorem sound (l t : List ℕ) (h : certified l t = true) :
    ∀ x ∈ l, central x → ¬ (Nat.Prime x ∧ Nat.Prime (n-x)) := by
  induction l generalizing t with
  | nil => simp
  | cons x l ih =>
    cases t with
    | nil => simp [certified] at h
    | cons a t =>
      rw [certified, Bool.and_eq_true, decide_eq_true_eq] at h
      intro y hy hc hp
      rcases List.mem_cons.mp hy with rfl | hy
      · obtain ⟨ha, hd⟩ := h.1.resolve_left (not_not.mpr hc)
        rcases hd with ⟨hlt,hd⟩ | ⟨hlt,hd⟩
        · rcases (Nat.dvd_prime hp.1).mp hd with H|H <;> omega
        · rcases (Nat.dvd_prime hp.2).mp hd with H|H <;> omega
      · exact ih t h.2 y hy hc hp

theorem steps (k : ℕ) : k ∈ ks ↔ k.Prime ∧ k^4 ≤ n ∧ n < (2*k)^4 := by
  constructor
  · simp only [ks, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num [n]
  · rintro ⟨hp,hl,hu⟩
    unfold n at hl hu
    have h1 : 24 ≤ k := by
      by_contra! hk
      have H := Nat.pow_le_pow_left (show 2*k ≤ 46 by omega) 4
      omega
    have h2 : k ≤ 47 := by
      by_contra! hk
      have H := Nat.pow_le_pow_left (show 48 ≤ k by omega) 4
      omega
    interval_cases k <;> norm_num at hp <;> decide

def witnesses : List ℕ := [3,3,3,3,5,5,5,5,3,3,3,3,5,5,3,3,
  3,3,157,79,3,3,3,3,3,3,5,5,3,3,1553,829,
  3,3,3,3,0,0,0,0,0,0,0,0,0,0,0,0,
  3,3,5,5,3,3,5,5,3,3,3,3,5,5,3,3,
  3,3,11,359,3,3,3,3,3,3,3,3,5,5,19,53,
  3,3,3,3,0,0,0,0,0,0,0,0,0,0,0,0,
  3,3,797,11,3,3,23,29,3,3,3,3,7,449,3,3,
  3,3,5,5,3,3,3,3,3,3,3,3,5,5,523,1091,
  3,3,3,3,0,0,0,0,0,0,0,0,0,0,0,0,
  3,3,3,3,1499,7,5,5,3,3,3,3,5,5,3,3,
  3,3,61,17,3,3,3,3,3,3,5,5,3,3,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  3,3,7,11,3,3,103,37,3,3,3,3,29,13,3,3,
  3,3,5,5,3,3,3,3,3,3,3,3,5,5,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  3,3,3,3,13,11,11,37,3,3,3,3,17,7,3,3,
  3,3,5,5,3,3,3,3,3,3,5,5,3,3,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem allFail : ∀ x ∈ xs, central x → ¬ (Nat.Prime x ∧ Nat.Prime (n-x)) := by
  exact sound xs witnesses (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem count : xs.length = 288 ∧ (xs.filter (fun x => decide (central x))).length = 198 := by
  decide +kernel

def D (k : ℕ) := 5*k*(3677+691)
def pair (x a b : ℕ) : Prop := a.Prime ∧ b.Prime ∧ a < b ∧ n^2 < a^5 ∧ x=a*b
def doubleHit (k : ℕ) := k ∈ ks ∧ central (q-D k) ∧ central (q+D k) ∧
    Nat.Prime (q-D k) ∧ Nat.Prime (q+D k)

set_option maxHeartbeats 4000000 in
theorem anchor :
    Even n ∧ p.Prime ∧ Nat.Prime 691 ∧ Nat.Prime 3677 ∧ n = p+q ∧
    691^11 > n^3 ∧ (691 : ℕ) < 3677 ∧ (3:ℕ) ∣ 3677+691 ∧ ¬(3:ℕ) ∣ 3677-691 ∧
    doubleHit 29 ∧ doubleHit 37 ∧
    pair (p-D 29) 829 2273 ∧ pair (p+D 29) 1553 2029 ∧
    pair (p-D 37) 1091 1567 ∧ pair (p+D 37) 523 6359 := by
  norm_num [n,p,q,D,ks,pair,doubleHit,central,Nat.even_iff]

def entries : List ℕ :=
  [p,q,p-D 29,p+D 29,q-D 29,q+D 29,p-D 37,p+D 37,q-D 37,q+D 37]

theorem separated :
    (D 29 :: entries).Pairwise Nat.Coprime ∧ (D 37 :: entries).Pairwise Nat.Coprime := by
  decide

theorem outside :
    47 ∈ ks ∧ ¬central (q-D 47) ∧ (q-D 47).Prime ∧ (p+D 47).Prime ∧
    n = (q-D 47) + (p+D 47) := by
  norm_num [n,p,q,D,ks,central]

#print axioms sound
#print axioms steps
#print axioms allFail
#print axioms count
#print axioms anchor
#print axioms separated
#print axioms outside

end Alt95
