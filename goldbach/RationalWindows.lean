/-
Model: GPT-6 (OpenAI Codex)
Model user: seafire (GitHub @Ununi1)
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Prime-free windows at all the upper rational grid points simultaneously.
All distances are expressed by inequalities on natural numbers.
-/
namespace RationalWindows

def Close (N p a D k : ℕ) : Prop :=
  a*N ≤ D*p + D*k ∧ D*p ≤ a*N + D*k

def Multiple (M k : ℕ) : Prop :=
  0 < M ∧ ∀ r : ℕ, 2 ≤ r → r ≤ 3*k+4 → r ∣ M

def seed (k : ℕ) := 2*k + 4

theorem upper {N p a D M k : ℕ} (hM : Multiple M k)
    (hD : 0 < D) (hN : N = seed k + D*M)
    (ha : a ≤ D) (hu : D ≤ 2*a) (h : Close N p a D k) : ¬ p.Prime := by
  unfold Close at h
  unfold seed at hN
  rw [hN] at h
  have lo : a*M + 2 ≤ p := by
    apply Nat.le_of_mul_le_mul_left _ hD
    nlinarith [Nat.mul_le_mul_right k hu, h.1]
  have hi : p ≤ a*M+(3*k+4) := by
    apply Nat.le_of_mul_le_mul_left _ hD
    nlinarith [Nat.mul_le_mul_right k ha, h.2]
  have ha' : 0 < a := by omega
  have hpos := Nat.mul_pos ha' hM.1
  have hd := hM.2 (p-a*M) (by omega) (by omega)
  intro hp
  apply (Nat.prime_def_lt'.mp hp).2 (p-a*M) (by omega) (by omega)
  have hh := Nat.dvd_add (dvd_refl (p-a*M)) (dvd_mul_of_dvd_right hd a)
  rwa [Nat.sub_add_cancel (by omega : a*M ≤ p)] at hh

theorem reflect {N p q a b D k : ℕ} (hs : p+q=N)
    (ht : a+b=D) (h : Close N p a D k) : Close N q b D k := by
  unfold Close at *
  subst N
  subst D
  constructor <;> nlinarith [h.1,h.2]

theorem grid {N p q a D M k : ℕ} (hM : Multiple M k)
    (hD : 0 < D) (hN : N = seed k + D*M)
    (hs : p+q=N) (hp : p.Prime) (hq : q.Prime) (ha : a ≤ D) :
    ¬ Close N p a D k := by
  intro h
  by_cases hu : D ≤ 2*a
  · exact upper hM hD hN ha hu h hp
  · have hr := reflect (b:=D-a) hs (by omega) h
    exact upper hM hD hN (by omega) (by omega) hr hq

theorem factorial_multiple (k : ℕ) : Multiple ((3*k+4).factorial) k := by
  exact ⟨Nat.factorial_pos _, fun _ h1 h2 => Nat.dvd_factorial (by omega) h2⟩

theorem all_denominators {N p q a b D M k : ℕ} (hM : Multiple M k)
    (hD : 0 < D) (hN : N = seed k + D*M)
    (hs : p+q=N) (hp : p.Prime) (hq : q.Prime) (ha : a ≤ b) (hb : b ∣ D) :
    ¬ Close N p a b k := by
  intro h
  obtain ⟨l,rfl⟩ := hb
  apply grid hM hD hN hs hp hq (Nat.mul_le_mul_right l ha)
  unfold Close at *
  constructor
  · calc
      a*l*N = a*N*l := by ring
      _ ≤ (b*p+b*k)*l := Nat.mul_le_mul_right l h.1
      _ = b*l*p+b*l*k := by ring
  · calc
      b*l*p = b*p*l := by ring
      _ ≤ (a*N+b*k)*l := Nat.mul_le_mul_right l h.2
      _ = a*l*N+b*l*k := by ring

theorem simultaneous (k t : ℕ) (ht : 0 < t) :
    let M := (3*k+4).factorial
    let N := seed k + (M*t)*M
    ∀ p q a b : ℕ, p+q=N → p.Prime → q.Prime → a ≤ b → 0 < b →
      b ≤ 3*k+4 → ¬ Close N p a b k := by
  intro M N p q a b hs hp hq ha hb hbk
  have ht' : 0 < M*t := Nat.mul_pos (Nat.factorial_pos _) ht
  exact all_denominators (factorial_multiple k) ht' rfl hs hp hq ha
    (dvd_mul_of_dvd_left (Nat.dvd_factorial hb hbk) t)

end RationalWindows
#print axioms RationalWindows.all_denominators
#print axioms RationalWindows.simultaneous
#print axioms RationalWindows.upper
#print axioms RationalWindows.reflect
#print axioms RationalWindows.grid
#print axioms RationalWindows.factorial_multiple
