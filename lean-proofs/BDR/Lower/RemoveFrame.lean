import BDR.Lower.Squares

/-!
# Removing a frame by cuts

The only approximations we use are lower bounds on cut slacks. A cut
in the small rectangle lifts to a cut in the square by adding the row
anchor and helpers and the padding columns. This avoids any choice
of a matrix realizing the square.
-/
namespace BDR.Lower
open Multiset

/-- A bound on the deficit, uniform over all choices of rows and columns. -/
def CutBound (δ : ℤ) (r c : Bag) : Prop :=
  ∀ i ≤ r, ∀ j ≤ c, i.sum ≤ num i * (num c - num j) + j.sum + δ

theorem Gale.bound {r c : Bag} (h : Gale r c) : CutBound 0 r c := by
  intro i hi j hj
  rw [add_zero]
  exact h.cut hi hj

namespace Tip
variable {Q T k g : ℤ} {a b : Tip} {r c : Batch}

theorem force_size {s t : ℤ} (ha : a.Good Q T) (hb : b.Good Q T)
    (hc : num c.all ≤ T)
    (h : Gale (a.line Q T k s r) (b.line Q T k t c)) :
    a.target ≤ num c.all := by
  have f := h.cut ((le_add_right (a.top Q T) _).trans (le_add_right _ _))
    (le_add_left (copies (pad Q T c) 1) _)
  have hn := pad_nn hb hc
  rw [num_line _ hb hc, sum_top _ _ ha.Tpos.le, num_top _ _ ha.Tpos.le,
    num_copies hn, mass_copies hn, pad] at f
  by_contra! e
  have z := mul_le_mul_of_nonneg_left (show num c.all + 1 ≤ a.target by omega) ha.Tpos.le
  linarith [ha.low]

theorem remove (ha : a.Good Q T) (hb : b.Good Q T)
    (hk : 0 ≤ k) (hc : num c.all = a.target)
    (h : Gale (a.line Q T k 1 r) (b.line Q T k (-1) c)) :
    CutBound a.fee r.all c.all := by
  intro i hi j hj
  obtain ⟨u, v, hu, rfl⟩ := Batch.lift_sub hi
  obtain ⟨w, z, hw, rfl⟩ := Batch.lift_sub hj
  have h₀ : u.code T k 1 ≤ r.code T k 1 := (le_add_right _ _).trans_eq (hu.join T k 1)
  have h₁ : w.code T k (-1) ≤ c.code T k (-1) := (le_add_right _ _).trans_eq (hw.join T k (-1))
  have f := h.cut ((add_le_add (le_refl (a.top Q T)) h₀).trans (le_add_right _ _))
    (add_le_add (h₁.trans (le_add_left _ _)) (le_refl (copies (pad Q T c) 1)))
  have nc := hc.trans_le ha.small.le
  have hn := pad_nn hb nc
  rw [num_line _ hb nc] at f
  simp only [sum_add, Batch.sum_code, num_add, Batch.num_code, num_top _ _ ha.Tpos.le,
    sum_top _ _ ha.Tpos.le, num_copies hn, mass_copies hn] at f
  rw [pad, hc] at f
  rw [hc]
  linarith only [f, Batch.fee_nn hk u, Batch.fee_nn hk w]

theorem remove_balance (ha : a.Good Q T) (hb : b.Good Q T)
    (hr : num r.all = b.target) (hc : num c.all = a.target)
    (h : Gale (a.line Q T k 1 r) (b.line Q T k (-1) c)) :
    r.all.sum - c.all.sum + (r.fee k + c.fee k + b.fee - a.fee) = 0 := by
  have e := h.balance
  rw [sum_line _ ha (hr.trans_le hb.small.le), sum_line _ hb (hc.trans_le ha.small.le),
    hr,hc] at e
  linarith

end Tip

/-- Both dimensions are exact, since their lower bounds add up to
the number of available occurrences. -/
theorem force_dims {Q T k : ℤ} {a b c d : Tip} {r l x y x' y' : Batch}
    (ha : a.Good Q T) (hb : b.Good Q T) (hc : c.Good Q T) (hd : d.Good Q T)
    (nr : num r.all = c.target + d.target) (nl : num l.all = a.target + b.target)
    (sr : num r.all ≤ T) (sl : num l.all ≤ T)
    (sx : r.Split x x') (sy : l.Split y y')
    (h : Gale (a.line Q T k 1 x) (c.line Q T k (-1) y))
    (h' : Gale (b.line Q T k 1 x') (d.line Q T k (-1) y')) :
    num x.all = c.target ∧ num y.all = a.target ∧
    num x'.all = d.target ∧ num y'.all = b.target := by
  have := Tip.force_size ha hc ((num_le sy.sub).trans sl) h
  have := Tip.force_size hb hd ((num_le sy.flip.sub).trans sl) h'
  have := Tip.force_size hc ha ((num_le sx.sub).trans sr) h.symm
  have := Tip.force_size hd hb ((num_le sx.flip.sub).trans sr) h'.symm
  rw [← sx.all_add, num_add] at nr
  rw [← sy.all_add, num_add] at nl
  omega

theorem mass_dvd {g : ℤ} {s : Bag} (h : ∀ x ∈ s, g ∣ x) : g ∣ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    rw [sum_cons]
    exact dvd_add (h x (mem_cons_self _ _)) (ih fun y hy => h y (mem_cons_of_mem hy))

theorem sep {a b g x : ℤ} (ha : g ∣ a) (hb : g ∣ b) (e : a-b+x=0)
    (lo : -g < x) (hi : x < g) : a = b ∧ x = 0 := by
  obtain ⟨p,hp⟩ := dvd_sub ha hb
  have z := peel (b := p) (by omega : x+g*p=0) lo hi
  omega

end BDR.Lower
