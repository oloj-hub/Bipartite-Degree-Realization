import BDR.VisitData
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Matched units on the comparison path

Divide the change of each window by the number of incident units. For
a matched pair the resulting sum is zero outside both grade intervals,
one between them and in the unit interval everywhere. The two corners
then suffice to compare the sums at every point on the path.
-/

namespace BDR.Sharp

open Finset

variable {ι : Type*} [LinearOrder ι] {x y : ι → ℕ}
  {V : Finset GridVisit} {z : GridVisit → GridVisit → ℕ}
  {D : GridVisit → ℕ → ℤ} {lo hi : GridVisit → ℕ} {X : ℕ → Bool}

private def share (D : ℕ → ℤ) (g u : ℕ) : ℚ := (D u : ℚ) / g

private theorem compare_pair (dec : Antitone x) (inc : Monotone y)
    {P Q : ℕ → ℤ} {a b c d g k : ℕ} (hg : 0 < g) (hk : 0 < k)
    (hP : Change a b g true P) (hQ : Change c d k false Q)
    (h : Corners x y a b c d) (i : ι) :
    share P g (x i) + share Q k (x i) ≤ share P g (y i) + share Q k (y i) := by
  have hg' : (0 : ℚ) < g := Nat.cast_pos.mpr hg
  have hk' : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have p0 (u) (hu : b ≤ u) : share P g u = 0 := by simp [share, hP.after u hu]
  have p1 (u) (hu : u ≤ a) : share P g u = 1 := by
    simp [share, hP.before u hu, div_self hg'.ne']
  have q0 (u) (hu : d ≤ u) : share Q k u = 0 := by simp [share, hQ.after u hu]
  have q1 (u) (hu : u ≤ c) : share Q k u = -1 := by
    simp [share, hQ.before u hu, neg_div, div_self hk'.ne']
  have hab : a < b := by
    by_contra! h'
    have e := (p0 a h').symm.trans (p1 a le_rfl)
    exact zero_ne_one e
  have hcd : c < d := by
    by_contra! h'
    have e := (q0 c h').symm.trans (q1 c le_rfl)
    simp at e
  have lower (u) : 0 ≤ share P g u + share Q k u := by
    rcases le_total u a with hu | hu
    · rw [p1 u hu, add_comm, ← neg_le_iff_add_nonneg, share, le_div_iff₀ hk']
      have hq : -(k : ℤ) ≤ Q u ∧ Q u ≤ 0 := hQ.bounds u
      simpa using (Int.cast_le (R := ℚ)).mpr hq.1
    · rw [q0 u (h.sep.le.trans hu), add_zero]
      have hp : 0 ≤ P u ∧ P u ≤ g := hP.bounds u
      exact div_nonneg (Int.cast_nonneg hp.1) hg'.le
  have upper (u) : share P g u + share Q k u ≤ 1 := by
    have hp : 0 ≤ P u ∧ P u ≤ g := hP.bounds u
    have hq : -(k : ℤ) ≤ Q u ∧ Q u ≤ 0 := hQ.bounds u
    have hq' : (Q u : ℚ) ≤ 0 := by simpa using (Int.cast_le (R := ℚ)).mpr hq.2
    apply (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hq' hk'.le)).trans
    apply (div_le_one hg').mpr
    simpa using (Int.cast_le (R := ℚ)).mpr hp.2
  obtain ⟨s, xs, ys⟩ := h.a
  obtain ⟨t, xt, yt⟩ := h.b
  rcases le_total i s with his | hsi
  · have hw := xs.trans (dec his)
    rw [p0 _ hw, q0 _ (h.sep.le.trans (hab.le.trans hw)), add_zero]
    exact lower _
  rcases le_total t i with hti | hit
  · have hw := (dec hti).trans xt
    rw [p1 _ (hw.trans (hcd.le.trans h.sep.le)), q1 _ hw, add_neg_cancel]
    exact lower _
  rw [p1 _ ((inc hit).trans yt), q0 _ (ys.trans (inc hsi)), add_zero]
  exact upper _

/-- Sum over endpoints first, or over oriented edges first. -/
private theorem sum_incident {R : Type} [Semiring R] (V : Finset GridVisit)
    (z : GridVisit → GridVisit → ℕ) (f : GridVisit → R) :
    ∑ w ∈ V, (MarkedGrid.incident V z w : R) * f w =
      ∑ w ∈ V, ∑ v ∈ V, (z w v : R) * (f w + f v) := by
  simp only [MarkedGrid.incident, Nat.cast_sum, Finset.sum_mul, Nat.cast_add, add_mul,
    mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun w v => (z v w : R) * f w)]

omit [LinearOrder ι] in
/-- Each incident unit appears once on each side with opposite signs. -/
theorem visit_balance (_pos : ∀ w ∈ V, 0 < MarkedGrid.incident V z w)
    (corners : ∀ w ∈ V, ∀ v ∈ V, 0 < z w v → PairCorners x y lo hi X w v) :
    (∑ w ∈ V, if X w.row then (MarkedGrid.incident V z w : ℤ)
      else -(MarkedGrid.incident V z w : ℤ)) = 0 := by
  let s : GridVisit → ℤ := fun w => if X w.row then 1 else -1
  calc
    _ = ∑ w ∈ V, (MarkedGrid.incident V z w : ℤ) * s w := by
      apply sum_congr rfl
      intro w _
      cases hw : X w.row <;> simp [s, hw]
    _ = _ := by
      rw [sum_incident]
      refine sum_eq_zero fun w hw => sum_eq_zero fun v hv => ?_
      rcases Nat.eq_zero_or_pos (z w v) with e | h
      · simp [e]
      have hn := (corners w hw v hv h).1
      cases ew : X w.row <;> cases ev : X v.row <;> simp [s, ew, ev] at hn ⊢

private theorem sum_shares (pos : ∀ w ∈ V, 0 < MarkedGrid.incident V z w)
    (D : GridVisit → ℕ → ℤ) (u : ℕ) :
    ((∑ w ∈ V, D w u : ℤ) : ℚ) =
      ∑ w ∈ V, ∑ v ∈ V, (z w v : ℚ) *
        (share (D w) (MarkedGrid.incident V z w) u +
          share (D v) (MarkedGrid.incident V z v) u) := by
  rw [Int.cast_sum, ← sum_incident V z
    (fun w => share (D w) (MarkedGrid.incident V z w) u)]
  refine sum_congr rfl fun w hw => ?_
  exact (mul_div_cancel₀ _ (Nat.cast_pos.mpr (pos w hw)).ne').symm

/-- Summing the comparisons over the matched units exactly recovers
the unscaled integer changes at the two thresholds. -/
theorem visit_compare (dec : Antitone x) (inc : Monotone y)
    (pos : ∀ w ∈ V, 0 < MarkedGrid.incident V z w)
    (change : ∀ w ∈ V, Change (lo w) (hi w) (MarkedGrid.incident V z w) (X w.row) (D w))
    (corners : ∀ w ∈ V, ∀ v ∈ V, 0 < z w v → PairCorners x y lo hi X w v)
    (i : ι) : (∑ w ∈ V, D w (x i)) ≤ ∑ w ∈ V, D w (y i) := by
  rw [← Int.cast_le (R := ℚ), sum_shares pos, sum_shares pos]
  refine sum_le_sum fun w hw => sum_le_sum fun v hv => ?_
  rcases Nat.eq_zero_or_pos (z w v) with e | h
  · simp [e]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  obtain ⟨hne, hc⟩ := corners w hw v hv h
  have cw := change w hw
  have cv := change v hv
  cases ew : X w.row <;> cases ev : X v.row <;> simp [ew, ev] at hne hc cw cv
  · rw [add_comm, add_comm (share (D w) _ (y i))]
    exact compare_pair dec inc (pos v hv) (pos w hw) cv cw hc i
  · exact compare_pair dec inc (pos w hw) (pos v hv) cw cv hc i

end BDR.Sharp
