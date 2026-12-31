import BDR.Lower.Pins

/-!
# Enlarging the margins

On each axis of each square, a single anchor and T helpers will force
the number of old vertices on the opposite axis. A large label on every
helper is deducted from its anchor. These terms have zero net effect
when the helpers stay with their anchor.
-/
namespace BDR.Lower
open Multiset

structure Tip where
  target : ℤ
  fee : ℤ
  label : ℤ

namespace Tip
variable {Q T k : ℤ} {a b : Tip}

def stock (Q T : ℤ) (a : Tip) (u v : ℤ) : Bag :=
  copies u (Q - T*a.label - a.fee) + copies v (1+T+a.target+a.label)

def top (Q T : ℤ) (a : Tip) : Bag := a.stock Q T 1 T

def pad (Q T : ℤ) (p : Batch) := Q - 1 - T - num p.all

def line (Q T k s : ℤ) (a : Tip) (p : Batch) :=
  a.top Q T + p.code T k s + copies (pad Q T p) 1

structure Good (Q T : ℤ) (a : Tip) : Prop where
  size : 0 ≤ a.target
  small : a.target < T
  free : 0 ≤ a.fee
  low : a.fee < T
  build : T ≤ a.label
  room : T*a.label + 10*T ≤ Q

theorem Good.Tpos (h : a.Good Q T) : 0 < T := h.size.trans_lt h.small

theorem Good.large (h : a.Good Q T) : T*T + 10*T ≤ Q := by
  linarith [h.room, mul_le_mul_of_nonneg_left h.build h.Tpos.le]

theorem Good.capacity (h : a.Good Q T) : 10*T ≤ Q := by
  linarith [h.large, mul_self_nonneg T]

theorem Good.bounds (h : a.Good Q T) {x : ℤ} {u v : ℤ} (hx : x ∈ a.stock Q T u v) :
    1+T+a.target ≤ x ∧ x ≤ Q := by
  have hm := h.Tpos
  have hg := h.build
  have hq := h.room
  have hf := h.free
  have hn := h.low
  have hw := h.small
  have hl : a.label ≤ T*a.label := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ T by omega) (show 0 ≤ a.label by omega)
  rcases mem_add.mp hx with H | H
  · have := eq_of_mem_replicate H
    omega
  · have := eq_of_mem_replicate H
    omega

theorem num_stock (a : Tip) (Q T : ℤ) {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    num (a.stock Q T u v) = u+v := by simp [stock, hu, hv]

theorem num_top (a : Tip) (Q : ℤ) (ht : 0 ≤ T) : num (a.top Q T) = 1+T :=
  num_stock _ _ _ (by decide) ht

theorem sum_stock (a : Tip) (Q T : ℤ) {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (a.stock Q T u v).sum =
      u*(Q-1) + (v-u*T)*a.label + (u+v) + v*(T+a.target) - u*a.fee := by
  simp only [stock, sum_add, mass_copies hu, mass_copies hv]
  ring

theorem sum_top (a : Tip) (Q : ℤ) (ht : 0 ≤ T) :
    (a.top Q T).sum = Q - a.fee + T*(1+T+a.target) := by
  unfold top
  rw [sum_stock a Q T (by decide) ht]
  ring

theorem pad_nn (h : a.Good Q T) {p : Batch} (hr : num p.all ≤ T) :
    0 ≤ pad Q T p := by
  unfold pad
  have := h.capacity
  have := h.Tpos
  omega

theorem num_line (s : ℤ) (h : a.Good Q T) {p : Batch} (hr : num p.all ≤ T) :
    num (a.line Q T k s p) = Q := by
  simp only [line, num_add, num_top _ _ h.Tpos.le, Batch.num_code, num_copies (pad_nn h hr)]
  unfold pad
  ring

theorem sum_line (s : ℤ) (h : a.Good Q T) {p : Batch} (hr : num p.all ≤ T) :
    (a.line Q T k s p).sum = 2*Q-1 + T*(T + a.target + num p.all) +
      p.all.sum + s*p.fee k - a.fee := by
  simp only [line, sum_add, sum_top _ _ h.Tpos.le, Batch.sum_code, mass_copies (pad_nn h hr)]
  unfold pad
  ring

/-- The two prescribed parts determine the deductions at the anchors. -/
theorem realize {r c : Batch} (ha : a.Good Q T) (hb : b.Good Q T)
    (hk : 1 ≤ k) (hr : num r.all = b.target) (hc : num c.all = a.target)
    (hu : ∀ x ∈ r.code T k 1, 1 ≤ x) (hv : ∀ x ∈ c.code T k (-1), 1 ≤ x)
    (hf : r.fee k + c.fee k + b.fee = a.fee) (h : Gale r.all c.all) :
    Gale (a.line Q T k 1 r) (b.line Q T k (-1) c) := by
  have hn := ha.Tpos.le
  have nr : num r.all ≤ T := hr.trans_le hb.small.le
  have nc : num c.all ≤ T := hc.trans_le ha.small.le
  have bal : (a.line Q T k 1 r).sum = (b.line Q T k (-1) c).sum := by
    rw [sum_line _ ha nr, sum_line _ hb nc, hr, hc, h.balance]
    linarith
  apply full_top (pad_nn ha nr) (pad_nn hb nc) _ _
    (fun x hx => le_trans (by decide) (hu x hx)) (fun x hx => le_trans (by decide) (hv x hx)) bal
  · intro i hi j hj
    obtain ⟨u, u', hr', rfl⟩ := Batch.sub_code hi
    obtain ⟨v, v', hc', rfl⟩ := Batch.sub_code hj
    have cut := h.joint hr'.sub hc'.sub
    have charge := hr'.fee_le (show 0 ≤ k by omega)
    have pos := Batch.fee_nn (by omega : 0 ≤ k) v
    change _ ≤ (a.line Q T k 1 r).sum + _
    rw [sum_line _ ha nr, hr]
    simp only [sum_add, sum_top _ _ hn, Batch.sum_code, num_add, num_top _ _ hn, Batch.num_code]
    linarith [hb.free]
  · intro x hx
    rw [num_add, num_top _ _ hn, Batch.num_code, hc]
    exact (ha.bounds hx).1
  · intro x hx
    rw [num_add, num_top _ _ hn, Batch.num_code, hr]
    exact (hb.bounds hx).1

end Tip
end BDR.Lower
