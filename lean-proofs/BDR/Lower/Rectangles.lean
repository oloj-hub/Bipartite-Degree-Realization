import BDR.Lower.Cuts
import Mathlib.Tactic.LinearCombination

/-!
# A single list for two rectangles

Subtract each prescribed margin from the full degree of a high or low
vertex. Equality in the cut on all high vertices forces the high block
to be complete bipartite and the low block empty. What remains, after
complementing, has a common height Q. Its two widths may still differ.
-/

namespace BDR.Lower
open Multiset

def degrees (Q : ℤ) (u v : Bag) := rev (2*Q) u + rev Q v

theorem squares_to_bdr {Q : ℤ} {a b c d : Bag} (ha : num a = Q) (hb : num b = Q)
    (hc : num c = Q) (hd : num d = Q) (h : Gale a c) (g : Gale b d) :
    dividesBDR (degrees Q (a+b) (c+d)) := by
  have H := h.compl.cross g.compl
  simp only [num_rev, ha, hb, hc, hd, shift_rev, ← two_mul] at H
  refine ⟨_, _, ?_, H⟩
  rw [degrees, rev_add, rev_add]
  ac_rfl

/-- An arbitrary split into two rectangles. The offset d records the excess
width in the first rectangle, hence the loss of width in the other. -/
def Rectangles (Q : ℤ) (u v : Bag) : Prop :=
  ∃ (a b c d : Bag) (e : ℤ), a+b = u ∧ c+d = v ∧
    num a = Q ∧ num b = Q ∧ num c = Q+e ∧ num d = Q-e ∧
    Gale (shift e a) c ∧ Gale (shift (-e) b) d

private theorem from_cross {a b c d : Bag} {Q e : ℤ}
    (ha : num a = Q) (hb : num b = Q) (hc : num c = Q + e)
    (h : Gale (rev (2*Q) a + rev Q d) (rev (2*Q) b + rev Q c))
    (hbal : (rev (2*Q) a).sum = Q^2 + (rev Q c).sum) :
    Gale (shift e a) c := by
  have t : (rev Q a).sum = (rev Q c).sum := by
    simp only [mass_rev, ha] at hbal ⊢
    linarith
  have u : Gale (shift (num (rev Q b)) (rev Q a) + rev Q d)
      (shift (num (rev Q a)) (rev Q b) + rev Q c) := by
    simpa only [num_rev, ha, hb, shift_rev, ← two_mul] using h
  have p := (u.uncross t).compl
  rw [num_rev, num_rev, ha, hc, rev_rev, rev_rev_eq, add_sub_cancel_left] at p
  exact p

theorem bdr_to_rectangles {Q : ℤ} {u v : Bag} (hu : num u = 2*Q)
    (hv : num v = 2*Q) (he : u.sum = v.sum) (h : dividesBDR (degrees Q u v)) :
    Rectangles Q u v := by
  obtain ⟨l,r,eq,G⟩ := h
  obtain ⟨A,D,B,C,hAB,hDC,rfl,rfl⟩ := divide eq
  obtain ⟨a,b,rfl,rfl,rfl⟩ := divideMap hAB
  obtain ⟨c,d,rfl,rfl,rfl⟩ := divideMap ((add_comm C D).trans hDC)
  simp only [num_add, sum_add] at hu hv he
  change Gale (rev (2*Q) a + rev Q d) (rev (2*Q) b + rev Q c) at G
  have h₁ := G.cut (le_add_right _ _) (le_add_left _ _)
  have h₂ := G.symm.cut (le_add_right _ _) (le_add_left _ _)
  simp only [num_add, num_rev, add_sub_cancel_right] at h₁ h₂
  have hhigh : (rev (2*Q) a).sum + (rev (2*Q) b).sum =
      2 * Q^2 + (rev Q c).sum + (rev Q d).sum := by
    simp only [mass_rev]
    linear_combination 2*Q*hu - Q*hv - he
  have hprod : Q^2 ≤ num a * num b := by linarith
  have ha : num a = Q := by
    have t := congrArg ((num a) * ·) hu
    nlinarith [sq_nonneg (num a-Q)]
  have hb : num b = Q := by omega
  rw [ha, hb] at h₁ h₂
  let e := num c - Q
  have hc : num c = Q + e := by unfold e; omega
  have hd : num d = Q - e := by unfold e; omega
  refine ⟨a,b,c,d,e,rfl,rfl,ha,hb,hc,hd,?_,?_⟩
  · exact from_cross ha hb hc G (by linarith)
  · exact from_cross hb ha (hd.trans (sub_eq_add_neg _ _)) G.symm (by linarith)

/-- Enough padding on the low side makes the full list graphical. -/
theorem graphical_margins {Q : ℤ} {u v : Bag}
    (hu : num u = 2*Q) (hv : num v = 2*Q) (he : u.sum = v.sum)
    (ru : ∀ x ∈ u, 1 ≤ x ∧ x ≤ Q) (rv : ∀ x ∈ v, 1 ≤ x ∧ x ≤ Q)
    (pad : copies Q 1 ≤ v) : Gale (rev Q u) (rev Q v) := by
  have hQ : 0 ≤ Q := by have := num_nn u; omega
  constructor
  · simp [hu, hv, he]
  intro I J hI hJ
  have hu' : ∀ x ∈ rev Q u, 0 ≤ x ∧ x ≤ Q-1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    specialize ru y hy
    omega
  have hv' : ∀ x ∈ rev Q v, 0 ≤ x ∧ x ≤ Q-1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    specialize rv y hy
    omega
  by_cases hk : num I ≤ Q-1
  · have hpad : copies Q (Q-1) ≤ rev Q v := by
      simpa only [map_copies, rev] using map_le_map (f := fun t => Q - t) pad
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hpad
    rw [ht] at hJ ⊢
    obtain ⟨p, q, hp, hq, rfl⟩ := parts hJ
    obtain ⟨m, hm, hm', rfl⟩ := fromCopies hQ hp
    have hq' := le_mass (z := 0) (s := q) (fun x hx =>
      (hv' x (Multiset.subset_of_le ((hq.trans (le_add_left _ _)).trans_eq ht.symm) hx)).1)
    have hi := mass_le (s := I) (z := Q-1) (fun x hx => (hu' x (subset_of_le hI hx)).2)
    simp only [num_add, num_copies hQ, num_copies hm, sum_add, mass_copies hm]
    linarith [mul_le_mul_of_nonneg_left hk hm, mul_le_mul_of_nonneg_left (num_le hq)
      (num_nn I), num_nn I]
  · obtain ⟨a, ha⟩ := Multiset.le_iff_exists_add.mp hI
    obtain ⟨b, hb⟩ := Multiset.le_iff_exists_add.mp hJ
    have hi := le_mass (s := a) (z := 0) (fun x hx =>
      (hu' x (subset_of_le ((le_add_left _ _).trans_eq ha.symm) hx)).1)
    have hj := mass_le (s := b) (z := num I) (fun x hx =>
      (hv' x (subset_of_le ((le_add_left _ _).trans_eq hb.symm) hx)).2.trans (by omega))
    have total : (rev Q u).sum = (rev Q v).sum := by simp [hu, hv, he]
    rw [ha, hb, sum_add, sum_add] at total
    rw [hb, num_add]
    linarith

end BDR.Lower
