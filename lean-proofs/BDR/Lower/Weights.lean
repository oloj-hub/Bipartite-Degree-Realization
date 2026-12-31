import BDR.Lower.CoreForward

/-!
# A weight for every transferable marker

Multiply the displacement of a marker by the largest scale, modulo HQ.
This reverses the order of the scales. The displacement from a parent
to a child now contributes less than one unit of the child's scale.

The bound holds for *any* submultiset, so a marker need not be
recognizable by its degree. The parameter b carries the contribution
per point from higher levels. The sign u distinguishes the matrices.
-/
namespace BDR.Lower.Tree
open Multiset

def Weighted (T : Tree) (u o b : ℤ) (x : Bag) (C : ℤ) : Prop :=
  ∀ y ≤ x, ∃ z, num y ≤ z ∧ z ≤ C ∧
    T.H*T.Q ∣ T.q T.d*u*(y.sum-num y*o)+T.H*b*num y - T.H*z

namespace Weighted

variable {T : Tree} {u o b C D : ℤ} {x y : Bag}

theorem weaken (h : T.Weighted u o b x C) (e : C ≤ D) : T.Weighted u o b x D := by
  intro a ha
  obtain ⟨z,l,r,p⟩ := h a ha
  exact ⟨z,l,r.trans e,p⟩

theorem add (h : T.Weighted u o b x C) (j : T.Weighted u o b y D) :
    T.Weighted u o b (x+y) (C+D) := by
  intro a ha
  obtain ⟨l,r,hl,hr,rfl⟩ := parts ha
  obtain ⟨z,hz,pz,ez⟩ := h _ hl
  obtain ⟨w,hw,pw,ew⟩ := j _ hr
  rw [num_add,sum_add]
  refine ⟨z+w,add_le_add hz hw,add_le_add pz pw,?_⟩
  convert dvd_add ez ew using 1
  · rfl
  all_goals ring

/-- Moving the origin may be paid for in the next value of b. -/
theorem move {r k a : ℤ} (h : T.Weighted u r k x C)
    (e : T.H*T.Q ∣ T.q T.d*u*(a+r-o) + T.H*b - T.H*k) :
    T.Weighted u o b (shift a x) C := by
  intro y hy
  obtain ⟨t,ht,rfl⟩ := fromMap hy
  obtain ⟨z,l,p,m⟩ := h _ ht
  change ∃ z, num (shift a t) ≤ z ∧ z ≤ C ∧ T.H*T.Q ∣
    T.q T.d*u*((shift a t).sum-num (shift a t)*o)+T.H*b*num (shift a t) - T.H*z
  simp only [num_shift,mass_shift]
  refine ⟨z,l,p,?_⟩
  convert dvd_add m (dvd_mul_of_dvd_left e (num t)) using 1
  · rfl
  all_goals ring

end Weighted

variable (T : Tree)

def perNode := 24*T.H*T.Λ*T.q T.d

theorem weight_one {u b : ℤ} (hu : |u| = 1) {s : ℕ} (hs : s ≤ T.d)
    (hb : |b| ≤ T.q (T.d-s)) (i : ℕ) {m k : ℤ} (hm : 0 ≤ m) (hk : k = 4 ∨ k = 5) :
    T.Weighted u (T.spot i s) b (copies m (T.atScale i u s k)) (m*(6*T.q (T.d-s))) := by
  intro x hx
  obtain ⟨j,hj,e,rfl⟩ := fromCopies hm hx
  have q := T.qpos (T.d-s)
  have h := abs_le.mp hb
  have l : 1 ≤ k*T.q (T.d-s)+b := by rcases hk with rfl|rfl <;> omega
  have r : k*T.q (T.d-s)+b ≤ 6*T.q (T.d-s) := by rcases hk with rfl|rfl <;> omega
  rw [num_copies hj,mass_copies hj,atScale]
  refine ⟨j*(k*T.q (T.d-s)+b),le_mul_of_one_le_right hj l,
    mul_le_mul e r (by omega) hm,?_⟩
  have d := dvd_mul_of_dvd_left (mul_dvd_mul_left T.H (T.reverse hs)) (j*k)
  convert d using 1
  · rfl
  rcases (show u = 1 ∨ u = -1 by
    rcases le_or_gt 0 u with e|e
    · exact .inl ((abs_of_nonneg e).symm.trans hu)
    · rw [abs_of_neg e] at hu; omega) with rfl|rfl <;> ring

theorem weight_node {u b : ℤ} (hu : |u| = 1) {s : ℕ} (hs : s ≤ T.d)
    (hb : |b| ≤ T.q (T.d-s)) (i : ℕ) :
    T.Weighted u (T.spot i s) b (T.markers i u s) T.perNode := by
  obtain ⟨l,r,e⟩ := T.counts s
  apply ((T.weight_one hu hs hb i l (.inl rfl)).add
    (T.weight_one hu hs hb i r (.inr rfl))).weaken
  rw [← add_mul,e]
  have q := T.qpos (T.d-s)
  have a := T.w.big
  have n := T.Λbig
  have p := T.Hpos
  unfold perNode
  linarith only [q,mul_le_mul_of_nonneg_right (T.side_upper s) q.le,
    mul_le_mul_of_nonneg_left (T.prod hs) (mul_nonneg (by omega : 0 ≤ T.H)
      (by omega : 0 ≤ T.Λ))]

theorem weight_change {u b : ℤ} (hu : |u| = 1) {s : ℕ} (hs : s+1 ≤ T.d)
    (hb : |b| ≤ T.q (T.d-(s+1))) {c : ℤ} (hc : |c| ≤ 2*T.Λ) :
    |b + u*c*T.q (T.d-(s+1))| ≤ T.q (T.d-s) := by
  apply (abs_add_le _ _).trans
  have q := T.qpos (T.d-(s+1))
  rw [abs_mul,abs_mul,hu,one_mul,abs_of_pos q,show T.d-s = T.d-(s+1)+1 by omega]
  apply le_trans _ (T.times _)
  have w := T.Λsmall
  have h := T.Hbig
  have n := T.Hpos
  linarith only [hb,mul_le_mul_of_nonneg_right (show 1 + |c| ≤ T.H by omega) q.le]

end BDR.Lower.Tree
