import BDR.Lower.WriteCompare

/-!
# Reversing the scales

Index the sequence from a zero, so that the scale at level i is U(i+1).
The two addition formulas express the product bound and the modular
reversal without a separate case for the bottom level.
-/
namespace BDR.Lower

def U (a : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k+2 => a * U a (k+1) - U a k

variable {a : ℤ}
theorem U_step (a : ℤ) (i : ℕ) : U a (i+2) = a * U a (i+1) - U a i := by rw [U]

theorem U_add (a : ℤ) (i j : ℕ) :
    U a (i+1)*U a (j+1) - U a i*U a j = U a (i+j+1) := by
  induction i generalizing j with
  | zero => simp only [Nat.zero_add,U,one_mul,zero_mul,sub_zero]
  | succ i ih =>
    rw [show i.succ+j+1 = i+(j+1)+1 by omega,← ih (j+1)]
    rw [show i.succ+1 = i+2 by rfl,show j+1+1 = j+2 by rfl,U_step a i,U_step a j]
    ring

theorem U_reverse (a : ℤ) (i j : ℕ) :
    U a (i+j+1)*U a (i+1) - U a (i+j+2)*U a i = U a (j+1) := by
  induction i with
  | zero => simp only [Nat.zero_add,U,mul_one,mul_zero,sub_zero]
  | succ i ih =>
    rw [show i.succ+j = i+j+1 by omega,show i.succ+1 = i+2 by rfl,← ih,
      U_step a i,U_step a (i+j+1)]
    change U a (i+j+2)*_ - (a * U a (i+j+2) - U a (i+j+1))*U a (i+1) = _
    ring

theorem U_grow (h : 3 ≤ a) (i : ℕ) :
    0 ≤ U a i ∧ U a i + 1 ≤ U a (i+1) ∧ (a-1)*U a i ≤ U a (i+1) := by
  induction i with
  | zero => simp [U]
  | succ i ih =>
    change 0 ≤ U a (i+1) ∧ U a (i+1) + 1 ≤ U a (i+2) ∧ (a-1)*U a (i+1) ≤ U a (i+2)
    rw [U_step a i]
    have : 0 ≤ U a (i+1) := by omega
    exact ⟨this,by linarith [mul_le_mul_of_nonneg_right h this],by linarith⟩

theorem U_pos (h : 3 ≤ a) (i : ℕ) : 0 < U a (i+1) := by have := U_grow h i; omega

theorem U_twice (h : 3 ≤ a) (i : ℕ) : 2*U a i ≤ U a (i+1) := by
  have g := U_grow h i
  exact (mul_le_mul_of_nonneg_right (by omega : 2 ≤ a-1) g.1).trans g.2.2

theorem U_prod (h : 3 ≤ a) (i j : ℕ) :
    U a (i+1)*U a (j+1) ≤ 2*U a (i+j+1) := by
  have e := U_add a i j
  have b := mul_le_mul (U_twice h i) (show U a j ≤ U a (j+1) by have := U_grow h j; omega)
    (U_grow h j).1 (U_pos h i).le
  linarith

theorem U_upper (h : 3 ≤ a) (i : ℕ) : U a (i+1) ≤ a^i := by
  induction i with
  | zero => simp [U]
  | succ i ih =>
    change U a (i+2) ≤ _
    rw [U_step a i,pow_succ']
    exact (sub_le_self _ (U_grow h i).1).trans (mul_le_mul_of_nonneg_left ih (by omega))

structure Tree where
  w : Walk
  d : ℕ
  ok : w.Valid
  depth : w.p = 2^d

namespace Tree

def H (T : Tree) := T.w.g * T.w.N ^ (2*T.d+10)
def A (T : Tree) := T.H^2
def q (T : Tree) (i : ℕ) := U T.A (i+1)
def Q (T : Tree) := T.q (T.d+1)
def Λ (T : Tree) := T.w.B^4

variable (T : Tree)

theorem Npow {i : ℕ} (e : i ≤ 2*T.d+10) : T.w.g*T.w.N^i ≤ T.H :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by have := T.w.Nbig; omega) e)
    (by have := T.w.unit; omega)

theorem Hbig : 1000*T.w.N ≤ T.H := by
  have a := T.Npow (by omega : 1 ≤ 2*T.d+10)
  rw [pow_one] at a
  exact (mul_le_mul_of_nonneg_right T.w.unit.1 (by have := T.w.Nbig; omega)).trans a

theorem Hpos : 1000000 ≤ T.H := by have := T.Hbig; have := T.w.Nbig; omega

theorem Hunit : T.w.g ∣ T.H := dvd_mul_right _ _

theorem large : 3 ≤ T.A := by unfold A; nlinarith only [T.Hpos]

theorem qpos (s : ℕ) : 0 < T.q s := U_pos T.large _

@[simp] theorem q_zero : T.q 0 = 1 := rfl
theorem grow (s : ℕ) : (T.A-1)*T.q s ≤ T.q (s+1) := (U_grow T.large _).2.2

theorem times (s : ℕ) : T.H * T.q s ≤ T.q (s+1) :=
  (mul_le_mul_of_nonneg_right (show T.H ≤ T.A-1 by unfold A; nlinarith only [T.Hpos])
    (T.qpos s).le).trans (T.grow s)

theorem mono {i j : ℕ} (e : i ≤ j) : T.q i ≤ T.q j := by
  induction j,e using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (by have h := (U_grow T.large (j+1)).2.1; unfold q; omega)

theorem reverse {s : ℕ} (h : s ≤ T.d) : T.Q ∣ T.q T.d*T.q s - T.q (T.d-s) := by
  have e := U_reverse T.A s (T.d-s)
  rw [Nat.add_sub_of_le h] at e
  exact ⟨U T.A s,by unfold Q q; linarith only [e]⟩

theorem prod {s : ℕ} (h : s ≤ T.d) : T.q s*T.q (T.d-s) ≤ 2*T.q T.d := by
  simpa [q,Nat.add_sub_of_le h] using U_prod T.large s (T.d-s)

theorem Λbig : 1000*T.w.B ≤ T.Λ := by
  have := T.w.expand 1
  rw [pow_one] at this
  exact this.trans (T.w.powers (by decide))

theorem Λsmall : 1000*T.Λ ≤ T.w.N := T.w.cap (by decide)

end Tree
end BDR.Lower
