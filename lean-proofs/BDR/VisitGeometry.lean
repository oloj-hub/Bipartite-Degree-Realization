import BDR.VisitData

/-!
# Grade intervals of visits to a marked grid

The mark columns specify whole ranges of tracks. Neighboring rows use
opposite grade orders. A separating track and one contact on an outer
interface supply the two corners needed for an exchange. Windows on
different visits are disjoint even when the visits have the same row.
-/

namespace BDR.Sharp

open OrderedGrid.Grid Exchange

variable {n h q : ℕ} {G : Raw n h q} {d : ℕ → ℕ} {R S : Finset ℕ}
  {X : ℕ → Bool} {f g : ℕ → ℕ → ℕ} {ι : Type*} [LinearOrder ι]
  {x y : ι → ℕ} {w v : GridVisit}

private theorem track_bounds (hw : w.Interior h q) :
    w.row < h ∧ 3 ≤ w.start ∧ 0 < w.len ∧ w.start + w.len + 3 ≤ 4 * (q+2) := by
  unfold GridVisit.Interior at hw
  unfold GridVisit.start GridVisit.len
  omega

/-- The flank lemmas use only the endpoints of the two windows. -/
theorem visit_corners (C : G.ContactData n d R S X f g)
    (path : OnPath h (4*(q+2)) f g x y) (hw : w.Interior h q) (hv : v.Interior h q)
    (he : w.Edge v) : PairCorners x y (vlo G X) (vhi G X) X w v := by
  obtain ⟨hwrow, _, hwlen, hwend⟩ := track_bounds hw
  obtain ⟨hvrow, hvstart, hvlen, hvend⟩ := track_bounds hv
  have gap : v.start + v.len + 1 ≤ w.start := by
    unfold GridVisit.Edge at he
    unfold GridVisit.Interior at hv
    unfold GridVisit.start GridVisit.len
    omega
  let i := w.row - 1
  have wi : i + 1 = w.row := Nat.sub_add_cancel hw.1
  have vi : i + 2 = v.row := by rw [show i + 2 = i + 1 + 1 from rfl, wi, he.1]
  have hi : i + 3 < h := by have := hv.2.1; omega
  have ne : X w.row ≠ X v.row := by rw [← he.1]; exact C.tokens.alt _ hw.2.1
  let W : Window := ⟨vlo G X w, vhi G X w, 0, by simp⟩
  let V : Window := ⟨vlo G X v, vhi G X v, 0, by simp⟩
  refine ⟨ne, ?_⟩
  split
  · rename_i hx
    have hy : X v.row = false := Bool.eq_false_iff.mpr (fun e => ne (hx.trans e.symm))
    have pw : G.AtX n (i+1) w.start w.len W := by simp [wi, AtX, W, vlo, vhi, low, high, hx]
    have pv : G.AtY (i+2) v.start v.len V := by simp [vi, AtY, V, vlo, vhi, low, high, hy]
    have hxy := C.flanksXY path hi hwlen hvlen gap hwend (by rw [wi]; exact hx) pw pv
    exact ⟨C.across _ _ _ _ _ _ hwrow hvrow hx hy hwlen hvlen (by omega) (by omega),
      hxy.cornerA, hxy.cornerB⟩
  · rename_i hx
    have hy : X w.row = false := Bool.eq_false_iff.mpr hx
    have hx' : X v.row = true := Bool.eq_true_of_not_eq_false (fun e => ne (hy.trans e.symm))
    have pw : G.AtY (i+1) w.start w.len W := by simp [wi, AtY, W, vlo, vhi, low, high, hy]
    have pv : G.AtX n (i+2) v.start v.len V := by simp [vi, AtX, V, vlo, vhi, low, high, hx']
    have hyx := C.flanksYX path hi hwlen hvlen hvstart gap hwend (by rw [wi]; exact hy) pw pv
    exact ⟨C.across _ _ _ _ _ _ hvrow hwrow hx' hy hvlen hwlen (by omega) (by omega),
      hyx.cornerA, hyx.cornerB⟩

/-- Repeated visits to one side occur two rows apart. An intermediate
contact lies between the two windows if there is more than one such step. -/
private theorem later_rows (C : G.ContactData n d R S X f g)
    (i a s j b t : ℕ) (hij : i < j) (hj : j < h) (same : X i = X j)
    (hs : 0 < s) (ht : 0 < t) (he : a+s ≤ 4*(q+2)) (hf : b+t ≤ 4*(q+2)) :
    (X i = true → G.high n X j b t < G.low n X i a s) ∧
    (X i = false → G.high n X i a s < G.low n X j b t) := by
  induction j using Nat.strongRecOn generalizing b t with
  | ind j ih =>
    have gap : i+2 ≤ j := by
      by_contra! heq
      have eq : i+1 = j := by omega
      exact C.tokens.alt i (by omega) (eq.symm ▸ same)
    rcases gap.eq_or_lt with rfl | hlt
    · exact C.later i a s b t hj hs ht he hf
    let k := j - 2
    have hk : k+2 = j := by omega
    have hx : X i = X k := by
      have h₁ := C.tokens.alt k (by omega)
      have h₂ := C.tokens.alt (k+1) (by omega)
      rw [show k+1+1 = j from hk] at h₂
      rw [same]
      exact (show ∀ a b c : Bool, a ≠ b → b ≠ c → c = a by decide) _ _ _ h₁ h₂
    have early := ih k (by omega) 0 1 (by omega) (by omega) hx (by omega) (by omega)
    have late := C.later k 0 1 b t (by omega) (by omega) ht (by omega) hf
    rw [hk] at late
    have middle := C.first k 0 (by omega) (by omega)
    exact ⟨fun e => (late.1 (hx.symm.trans e)).trans_le
        ((middle.1.trans middle.2).trans (early.1 e).le),
      fun e => (early.2 e).trans_le
        ((middle.1.trans middle.2).trans (late.2 (hx.symm.trans e)).le)⟩

private theorem ordered_visits (C : G.ContactData n d R S X f g)
    (hw : w.Interior h q) (hv : v.Interior h q) (same : X w.row = X v.row)
    (order : w.row < v.row ∨ (w.row = v.row ∧ w.right < v.left)) :
    vhi G X w < vlo G X v ∨ vhi G X v < vlo G X w := by
  obtain ⟨hwrow, _, hwlen, hwend⟩ := track_bounds hw
  obtain ⟨hvrow, _, hvlen, hvend⟩ := track_bounds hv
  have cmp : (X w.row = true → vhi G X v < vlo G X w) ∧
      (X w.row = false → vhi G X w < vlo G X v) := by
    rcases order with earlier | ⟨row, left⟩
    · exact later_rows C _ _ _ _ _ _ earlier hvrow same hwlen hvlen (by omega) (by omega)
    have gap : w.start + w.len ≤ v.start := by
      unfold GridVisit.Interior at hw
      unfold GridVisit.start GridVisit.len
      omega
    unfold vhi vlo
    rw [row]
    exact C.tokens.separated _ _ _ _ _ hvrow hwlen hvlen gap (by omega)
  cases e : X w.row with
  | false => exact Or.inl (cmp.2 e)
  | true => exact Or.inr (cmp.1 e)

/-- Grade intervals on separated visits do not overlap. -/
theorem visit_disjoint (C : G.ContactData n d R S X f g)
    (hw : w.Interior h q) (hv : v.Interior h q) (hsep : w.Separated v) :
    vhi G X w < vlo G X v ∨ vhi G X v < vlo G X w := by
  by_cases same : X w.row = X v.row
  · rcases lt_trichotomy w.row v.row with lt | eq | gt
    · exact ordered_visits C hw hv same (.inl lt)
    · rcases hsep eq with lt | gt
      · exact ordered_visits C hw hv same (.inr ⟨eq, lt⟩)
      · exact (ordered_visits C hv hw same.symm (.inr ⟨eq.symm, gt⟩)).symm
    · exact (ordered_visits C hv hw same.symm (.inl gt)).symm
  obtain ⟨hwrow, _, hwlen, hwend⟩ := track_bounds hw
  obtain ⟨hvrow, _, hvlen, hvend⟩ := track_bounds hv
  cases ew : X w.row <;> cases ev : X v.row
  · exact (same (ew.trans ev.symm)).elim
  · exact .inl (C.across _ _ _ _ _ _ hvrow hwrow ev ew hvlen hwlen (by omega) (by omega))
  · exact .inr (C.across _ _ _ _ _ _ hwrow hvrow ew ev hwlen hvlen (by omega) (by omega))
  · exact (same (ew.trans ev.symm)).elim

end BDR.Sharp
