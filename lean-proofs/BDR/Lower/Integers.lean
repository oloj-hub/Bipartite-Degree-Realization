import BDR.Lower.Binary
import BDR.Lower.Bags

/-!
# Integer coordinates on the stack machine

Store the positive and negative parts separately. The arithmetic
lemmas include a polynomial bound on every intermediate counter.
-/

namespace BDR.Lower
open BDR.Machine

def signed (z : ℤ) := pair (Machine.num z.toNat) (Machine.num (-z).toNat)

structure ZVal (E : Env) (z : E → ℤ) : Prop where
  pos : Val E (fun i => (z i).toNat)
  neg : Val E (fun i => (-z i).toNat)

namespace ZVal

variable {E D : Env} {x y : E → ℤ} {m n : E → ℕ}

theorem can (a : ZVal E x) : Can E (fun i => signed (x i)) := a.pos.can.join a.neg.can

theorem of_can (h : Can E (fun i => signed (x i))) : ZVal E x :=
  ⟨Can.left h, Can.right h⟩

theorem pull (a : ZVal E x) (r : Into D E) : ZVal D (fun i => x (r i)) :=
  ⟨a.pos.pull r, a.neg.pull r⟩

theorem congr (a : ZVal E x) (e : ∀ i, x i = y i) : ZVal E y := funext e ▸ a

theorem const (E : Env) (z : ℤ) : ZVal E (fun _ => z) := ⟨Val.const E _,Val.const E _⟩

theorem diff (a : Val E m) (b : Val E n)
    (e : ∀ i, x i = (m i : ℤ) - n i) : ZVal E x := by
  exact ⟨(a.sub b).congr (fun i => by specialize e i; omega),
    (b.sub a).congr (fun i => by specialize e i; omega)⟩

theorem nat (a : Val E n) : ZVal E (fun i => (n i : ℤ)) :=
  diff a (Val.const _ 0) (by simp)

theorem minus (a : ZVal E x) : ZVal E (fun i => -x i) :=
  ⟨a.neg, a.pos.congr (by simp)⟩

theorem add (a : ZVal E x) (b : ZVal E y) : ZVal E (fun i => x i + y i) :=
  diff (a.pos.add b.pos) (a.neg.add b.neg) (fun _ => by omega)

theorem sub (a : ZVal E x) (b : ZVal E y) : ZVal E (fun i => x i - y i) :=
  (a.add b.minus).congr fun _ => (sub_eq_add_neg _ _).symm

theorem mul (a : ZVal E x) (b : ZVal E y) : ZVal E (fun i => x i * y i) := by
  apply diff ((a.pos.mul b.pos).add (a.neg.mul b.neg))
    ((a.pos.mul b.neg).add (a.neg.mul b.pos))
  intro i
  push_cast
  have p : x i = (↑(x i).toNat : ℤ) - ↑(-x i).toNat := by omega
  have q : y i = (↑(y i).toNat : ℤ) - ↑(-y i).toNat := by omega
  exact (congrArg₂ (· * ·) p q).trans (by ring)

theorem pow (a : ZVal E x) (j : ℕ) : ZVal E (fun i => x i ^ j) := by
  induction j with
  | zero => simpa using const E 1
  | succ j ih => exact (ih.mul a).congr fun _ => (pow_succ _ _).symm

theorem le (a : ZVal E x) (b : ZVal E y) : Check E (fun i => x i ≤ y i) :=
  (a.sub b).pos.zero.iff fun _ => by omega

theorem lt (a : ZVal E x) (b : ZVal E y) : Check E (fun i => x i < y i) :=
  ((b.sub a).pos.zero.not).iff fun _ => by omega

theorem eq (a : ZVal E x) (b : ZVal E y) : Check E (fun i => x i = y i) :=
  ((a.le b).and (b.le a)).iff (fun _ => le_antisymm_iff.symm)

theorem ite {P : E → Prop} [∀ i, Decidable (P i)] (p : Check E P)
    (a : ZVal E x) (b : ZVal E y) : ZVal E (fun i => if P i then x i else y i) :=
  of_can ((p.ite a.can b.can).congr fun i => by split <;> rfl)

theorem div (a : ZVal E x) (b : ZVal E y) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 < y i) :
    ZVal E (fun i => x i / y i) := by
  apply (nat (a.pos.quot b.pos (fun i => by specialize hy i; omega))).congr
  intro i
  rw [Int.natCast_ediv,Int.toNat_of_nonneg (hx i),Int.toNat_of_nonneg (hy i).le]

theorem powVar (a : ZVal E x) (b : Val E m) (hx : ∀ i, 0 < x i)
    (h : Small E (fun i => (x i ^ m i).toNat)) : ZVal E (fun i => x i ^ m i) := by
  have p : ∀ i, ((x i).toNat : ℤ) ^ m i = x i ^ m i := by
    intro i
    rw [Int.toNat_of_nonneg (hx i).le]
  have z : Small E (fun i => (x i).toNat ^ m i) := by
    apply h.mono
    intro i
    rw [← p i]
    simp
  exact (nat (a.pos.powVar b (fun i => by specialize hx i; omega) z)).congr
    (fun i => by rw [Nat.cast_pow, p])

end ZVal
end BDR.Lower
