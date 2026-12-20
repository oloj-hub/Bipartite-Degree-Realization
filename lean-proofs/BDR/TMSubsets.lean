import BDR.TMTable
import BDR.PacketList

/-! # Short arrays and the active positions of a packet -/

namespace BDR.Machine
open Finset Sharp

private def supportEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun f := univ.filter (fun x => f x = true)
  invFun s x := decide (x ∈ s)
  left_inv f := by funext x; simp
  right_inv s := by ext x; simp

variable {E : Env} {n m : E → ℕ} {d : ∀ i, Fin (n i) → ℕ}

theorem Pool.masks (v : Val E n) (bound : Small E (fun i => 2 ^ n i)) :
    Pool E (fun i => @mask (n i)) := by
  have a := (Pool.bool E).power v (bound.mono (by intro; simp))
  apply a.transfer _ (fun i => supportEquiv (n i)) (fun i => (supportEquiv (n i)).bijective)
  intro D r x hx
  apply hx.congr
  intro i
  unfold mask arrayWord
  congr 1
  funext j
  simp [supportEquiv]

theorem Val.max (a : Val E n) (b : Val E m) : Val E (fun i => Max.max (n i) (m i)) :=
  ((a.le b).choose b a).congr (by intro; simp [max_def])

theorem Mask.nonempty {s : ∀ i, Finset (Fin (n i))} (a : Mask E s) (v : Val E n) :
    Check E (fun i => (s i).Nonempty) :=
  ((Val.const _ 0).lt (a.card v)).iff (fun _ => card_pos)

def ShortLists (E : Env) (n : E → ℕ) :=
  Small E (fun i => n i ^ (32 * (Nat.log 2 (n i)+1)))

theorem ShortLists.pull {D : Env} (h : ShortLists E n) (r : Into D E) :
    ShortLists D (fun i => n (r i)) := r.small h

theorem Val.packetLimit (v : Val E n) : Val E (fun i => Sharp.packetLimit (n i)) :=
  (Val.const _ 4).mul v.succ.log.succ

theorem Degrees.packetArrays (h : Degrees E d) (b : ShortLists E n) :
    Pool E (fun i (x : Fin (packetLimit (n i)) → Fin (n i)) =>
      arrayWord (fun j => num j.val) x) := by
  apply (Pool.fin h.count).power h.count.packetLimit
  apply Poly.mono b
  intro i
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  have := packetLimit_le (h.large i)
  exact Nat.pow_le_pow_right (by have := h.large i; omega) (by omega)

theorem Degrees.packetMasks (h : Degrees E d) (b : ShortLists E n) :
    Pool E (fun i => @mask (packetLimit (n i))) := by
  apply Pool.masks h.count.packetLimit
  apply Poly.mono b
  intro i
  have := packetLimit_le (h.large i)
  exact (Nat.pow_le_pow_left (h.large i) _).trans
    (Nat.pow_le_pow_right (by have := h.large i; omega) (by omega))

def Indices (E : Env) {n m : E → ℕ} (x : ∀ i, Fin (m i) → Fin (n i)) : Prop :=
  Can E (fun i => arrayWord (fun j => num j.val) (x i))

theorem Indices.pull {D : Env} {x : ∀ i, Fin (m i) → Fin (n i)}
    (h : Indices E x) (r : Into D E) : Indices D (fun i => x (r i)) :=
  Can.pull h r

theorem Indices.get {x : ∀ i, Fin (m i) → Fin (n i)} (h : Indices E x)
    {j : ∀ i, Fin (m i)} (hj : Val E (fun i => (j i).val)) :
    Val E (fun i => (x i (j i)).val) :=
  Can.tabGet (f := fun i j => num (x i j).val) h hj

end BDR.Machine
