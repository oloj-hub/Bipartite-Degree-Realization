import BDR.Local

/-!
# Projecting the expanded paths back to grades

The X coordinates decrease weakly and the Y coordinates increase weakly.
Except possibly at the diagonal grade, all the copies of one grade form
an interval of one expanded path. Consecutive represented grades on the
same side are joined by the step at which the grade changes.
-/

open Finset

namespace BDR.Layout

variable {E : Type} {n : ℕ}

/-- Forget which copy of a grade is used by a contact. -/
def project (X Y : E → Fin (n + 1)) (r : E → ℕ) (v : E × Bool) : Fin (n + 1) :=
  if row r v % 2 = 0 then X v.1 else Y v.1

@[simp] theorem project_xEnd (X Y : E → Fin (n + 1)) (r : E → ℕ) (e : E) :
    project X Y r (xEnd r e) = X e := by
  rw [project, if_pos (xEnd_even r e)]
  rfl

@[simp] theorem project_yEnd (X Y : E → Fin (n + 1)) (r : E → ℕ) (e : E) :
    project X Y r (yEnd r e) = Y e := by
  rw [project, if_neg (show row r (yEnd r e) % 2 ≠ 0 by rw [yEnd_odd]; decide)]
  rfl

/-- Each original contact has an edge between its two copies. -/
theorem project_contact (x y r : E → ℕ) (X Y : E → Fin (n + 1)) (e : E) :
    ∃ u v, project X Y r u = X e ∧ project X Y r v = Y e ∧
      (expanded x y r).Adj u v := by
  refine ⟨xEnd r e, yEnd r e, project_xEnd _ _ _ _, project_yEnd _ _ _ _, ?_⟩
  rw [expanded, SimpleGraph.fromRel_adj]
  refine ⟨?_, .inl (.inl rfl)⟩
  intro he
  have h := xEnd_even r e
  rw [he, yEnd_odd] at h
  contradiction

private theorem endpoints (r : E → ℕ) (v : E × Bool) :
    (∃ a, v = xEnd r a) ∨ (∃ a, v = yEnd r a) := by
  rcases v with ⟨a, b⟩
  have h : (a, b) = xEnd r a ∨ (a, b) = yEnd r a := by
    cases b <;> by_cases he : r a % 2 = 0 <;> simp [xEnd, yEnd, he]
  exact h.imp (fun he => ⟨a, he⟩) (fun he => ⟨a, he⟩)

variable {x y : E → ℕ} {tag : E → Bool} {X Y : E → Fin (n + 1)} {t : Fin (n + 1)}

private theorem x_step (r : E → ℕ) {a b : E} (h : Next x a b) :
    (expanded x y r).Adj (xEnd r a) (xEnd r b) := by
  rw [expanded, SimpleGraph.fromRel_adj]
  refine ⟨?_, .inl (.inr (.inl ⟨xEnd_even r a, xEnd_even r b, h⟩))⟩
  exact fun he => (ne_of_lt h.1) (congrArg x (congrArg Prod.fst he))

private theorem y_step (r : E → ℕ) {a b : E} (h : Next y a b) :
    (expanded x y r).Adj (yEnd r a) (yEnd r b) := by
  rw [expanded, SimpleGraph.fromRel_adj]
  refine ⟨?_, .inl (.inr (.inr ⟨yEnd_odd r a, yEnd_odd r b, h⟩))⟩
  exact fun he => (ne_of_lt h.1) (congrArg y (congrArg Prod.fst he))

variable [Fintype E]

/-- The diagonal grade is kept even if no contact uses it. -/
def represented (X Y : E → Fin (n + 1)) (t : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  insert t ((univ.image X) ∪ (univ.image Y))

/-- Between a point satisfying P and a later point not satisfying P,
there is a consecutive pair at which P is lost. -/
private theorem next_change (inj : Function.Injective x) {a b : E} (hab : x a < x b)
    (P : E → Prop) (ha : P a) (hb : ¬P b) :
    ∃ u v, x a ≤ x u ∧ Next x u v ∧ x v ≤ x b ∧ P u ∧ ¬P v := by
  classical
  let s := univ.filter (fun e => P e ∧ x e ≤ x b)
  have hsa : a ∈ s := mem_filter.mpr ⟨mem_univ _, ha, hab.le⟩
  obtain ⟨u, hu, hmax⟩ := s.exists_max_image x ⟨a, hsa⟩
  obtain ⟨hpu, hub⟩ := (mem_filter.mp hu).2
  have hlt := lt_of_le_of_ne hub (fun he => hb (inj he ▸ hpu))
  let q := univ.filter (fun e => x u < x e)
  have hqb : b ∈ q := mem_filter.mpr ⟨mem_univ _, hlt⟩
  obtain ⟨v, hv, hmin⟩ := q.exists_min_image x ⟨b, hqb⟩
  have huv := (mem_filter.mp hv).2
  refine ⟨u, v, hmax a hsa, ⟨huv, ?_⟩, hmin b hqb, hpu, ?_⟩
  · intro c huc hcv
    exact (not_le_of_gt hcv) (hmin c (mem_filter.mpr ⟨mem_univ _, huc⟩))
  · intro hpv
    exact (not_le_of_gt huv) (hmax v (mem_filter.mpr ⟨mem_univ _, hpv, hmin b hqb⟩))

/-- Propagate a predicate along the steps inside an interval. -/
private theorem interval_iff (inj : Function.Injective x) (C P : E → Prop)
    (convex : ∀ a b c, x a ≤ x b → x b ≤ x c → C a → C c → C b)
    (step : ∀ i j, C i → C j → Next x i j → (P i ↔ P j))
    (a b : E) (ha : C a) (hb : C b) : P a ↔ P b := by
  have forward (i j : E) (hi : C i) (hj : C j) (hij : x i < x j) : P i ↔ P j := by
    by_contra hn
    obtain ⟨u, v, hlu, huv, hvr, hpu, hpv⟩ :=
      next_change inj hij (fun k => P i ↔ P k) Iff.rfl hn
    have hu := convex i u j hlu (huv.1.le.trans hvr) hi hj
    have hv := convex i v j (hlu.trans huv.1.le) hvr hi hj
    exact hpv (hpu.trans (step u v hu hv huv))
  rcases lt_trichotomy (x a) (x b) with h | h | h
  · exact forward a b ha hb h
  · rw [inj h]
  · exact (forward b a hb ha h).symm

omit [Fintype E] in
/-- Weak monotonicity in either direction follows by injectivity of ranks. -/
private theorem weak {R : E → E → Prop} (refl : ∀ i, R i i) (inj : Function.Injective x)
    (mono : ∀ i j, x i < x j → R i j) (i j : E) (h : x i ≤ x j) : R i j := by
  rcases h.lt_or_eq with hlt | heq
  · exact mono _ _ hlt
  · rw [inj heq]
    exact refl _

/-- Away from the diagonal, agreement across edges of a fiber gives
agreement between all copies of that grade. -/
theorem project_fiber (r : E → ℕ) (ord : Ordered x y tag)
    (mx : ∀ a b, x a < x b → X b ≤ X a)
    (my : ∀ a b, y a < y b → Y a ≤ Y b)
    (split : ∀ e, Y e ≤ t ∧ t ≤ X e) :
    ∀ v w, project X Y r v = project X Y r w → project X Y r v ≠ t →
      ∀ P : E × Bool → Prop,
        (∀ a b, project X Y r a = project X Y r v → project X Y r b = project X Y r v →
          (expanded x y r).Adj a b → (P a ↔ P b)) → (P v ↔ P w) := by
  intro v w he hne P step
  rcases endpoints r v with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases endpoints r w with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    simp only [project_xEnd, project_yEnd] at he hne step
  · have rev := weak (R := fun i j => X j ≤ X i) (fun _ => le_rfl) ord.injX mx
    refine interval_iff ord.injX (fun i => X i = X a) (fun i => P (xEnd r i)) ?_ ?_
      a b rfl he.symm
    · intro i j k hij hjk hi hk
      exact le_antisymm ((rev i j hij).trans_eq hi) (hk.symm.trans_le (rev j k hjk))
    · intro i j hi hj hn
      exact step _ _ ((project_xEnd X Y r i).trans hi)
        ((project_xEnd X Y r j).trans hj) (x_step r hn)
  · exact (hne (le_antisymm (he.trans_le (split b).1) (split a).2)).elim
  · exact (hne (le_antisymm (split a).1 ((split b).2.trans_eq he.symm))).elim
  · have fwd := weak (R := fun i j => Y i ≤ Y j) (fun _ => le_rfl) ord.injY my
    refine interval_iff ord.injY (fun i => Y i = Y a) (fun i => P (yEnd r i)) ?_ ?_
      a b rfl he.symm
    · intro i j k hij hjk hi hk
      exact le_antisymm ((fwd j k hjk).trans_eq hk) (hi.symm.trans_le (fwd i j hij))
    · intro i j hi hj hn
      exact step _ _ ((project_yEnd X Y r i).trans hi)
        ((project_yEnd X Y r j).trans hj) (y_step r hn)

/-- Consecutive represented grades are incident with the diagonal or
are the projections of consecutive endpoints on a public path. -/
theorem project_jump (r : E → ℕ) (ord : Ordered x y tag)
    (mx : ∀ a b, x a < x b → X b ≤ X a)
    (my : ∀ a b, y a < y b → Y a ≤ Y b)
    (split : ∀ e, Y e ≤ t ∧ t ≤ X e) :
    ∀ a ∈ represented X Y t, ∀ b ∈ represented X Y t, a < b →
      (∀ c ∈ represented X Y t, a < c → c < b → False) →
      a = t ∨ b = t ∨ ∃ u v, project X Y r u = a ∧ project X Y r v = b ∧
        (expanded x y r).Adj u v := by
  intro a ha b hb hab hgap
  by_cases hat : a = t
  · exact .inl hat
  by_cases hbt : b = t
  · exact .inr (.inl hbt)
  refine .inr (.inr ?_)
  have ht : t ∈ represented X Y t := mem_insert_self _ _
  have hx (e : E) : X e ∈ represented X Y t :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem X (mem_univ e)))
  have hy (e : E) : Y e ∈ represented X Y t :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem Y (mem_univ e)))
  have get (c : Fin (n+1)) (hc : c ∈ represented X Y t) (hne : c ≠ t) :
      (∃ e, X e = c) ∨ (∃ e, Y e = c) := by
    have h := (mem_insert.mp hc).resolve_left hne
    simpa only [mem_union, mem_image, mem_univ, true_and] using h
  rcases get a ha hat with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases get b hb hbt with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · -- X runs in decreasing grade order. Follow it from j to i.
    have rev := weak (R := fun u v => X v ≤ X u) (fun _ => le_rfl) ord.injX mx
    have hji : x j < x i := lt_of_not_ge fun h => not_le_of_gt hab (rev i j h)
    obtain ⟨u, v, _, huv, hvi, hu, hv⟩ :=
      next_change ord.injX hji (fun e => X e = X j) rfl (ne_of_lt hab)
    have hvb : X v < X j := lt_of_le_of_ne ((mx _ _ huv.1).trans_eq hu) hv
    have hva : X v = X i :=
      le_antisymm (le_of_not_gt fun hlt => hgap _ (hx v) hlt hvb) (rev v i hvi)
    refine ⟨xEnd r v, xEnd r u, ?_, ?_, (x_step (y := y) r huv).symm⟩
    · exact (project_xEnd X Y r v).trans hva
    · exact (project_xEnd X Y r u).trans hu
  · exact (not_le_of_gt hab ((split j).1.trans (split i).2)).elim
  · exact (hgap t ht (lt_of_le_of_ne (split i).1 hat)
      (lt_of_le_of_ne (split j).2 (Ne.symm hbt))).elim
  · -- Y runs in increasing grade order. Follow it from i to j.
    have fwd := weak (R := fun u v => Y u ≤ Y v) (fun _ => le_rfl) ord.injY my
    have hij : y i < y j := lt_of_not_ge fun h => not_le_of_gt hab (fwd j i h)
    obtain ⟨u, v, _, huv, hvj, hu, hv⟩ :=
      next_change ord.injY hij (fun e => Y e = Y i) rfl (ne_of_gt hab)
    have hav : Y i < Y v := lt_of_le_of_ne (hu.symm.trans_le (my _ _ huv.1)) (Ne.symm hv)
    have hvb : Y v = Y j :=
      le_antisymm (fwd v j hvj) (le_of_not_gt (hgap _ (hy v) hav))
    refine ⟨yEnd r u, yEnd r v, ?_, ?_, y_step r huv⟩
    · exact (project_yEnd X Y r u).trans hu
    · exact (project_yEnd X Y r v).trans hvb

end BDR.Layout
