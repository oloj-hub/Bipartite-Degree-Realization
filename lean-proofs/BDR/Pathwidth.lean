import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose

/-!
# Pathwidth and vertex separation

The bags of a path decomposition are indexed by a finite linear order.
For a fixed enumeration, the boundary at time `t` consists of the vertices
among the first `t` that still have a neighbor outside that prefix.
-/

namespace BDR

variable {V : Type*} {m n k : ℕ}

/-- Every vertex occupies a nonempty interval of bags, and adjacent
vertices occur together in a bag. -/
structure IsPathDecomposition (G : SimpleGraph V) (bags : Fin m → Finset V) : Prop where
  cover : ∀ v, ∃ i, v ∈ bags i
  edge : ∀ ⦃v w⦄, G.Adj v w → ∃ i, v ∈ bags i ∧ w ∈ bags i
  interval : ∀ ⦃v i j l⦄, i ≤ j → j ≤ l → v ∈ bags i → v ∈ bags l → v ∈ bags j

/-- The width is at most `k` when each bag has at most `k + 1` vertices. -/
def HasPathwidthAtMost (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (bags : Fin m → Finset V),
    IsPathDecomposition G bags ∧ ∀ i, (bags i).card ≤ k + 1

variable [Fintype V]

/-- Processed vertices with an unprocessed neighbor at a given prefix. -/
noncomputable def prefixBoundary (G : SimpleGraph V) (e : Fin n ≃ V) (t : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    (e.symm v).val < t ∧ ∃ w, G.Adj v w ∧ t ≤ (e.symm w).val

@[simp] theorem mem_prefixBoundary {G : SimpleGraph V} {e : Fin n ≃ V} {t : ℕ} {v : V} :
    v ∈ prefixBoundary G e t ↔
      (e.symm v).val < t ∧ ∃ w, G.Adj v w ∧ t ≤ (e.symm w).val := by
  classical
  simp [prefixBoundary]

/-- The vertex separation of `G` is at most `k` for some enumeration. -/
def HasVertexSeparationAtMost (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (e : Fin n ≃ V), ∀ t, (prefixBoundary G e t).card ≤ k

variable {G : SimpleGraph V}

/-- Sort vertices by the first bag in which they appear. Ties may be
broken arbitrarily, since the next vertex lies outside the boundary. -/
theorem HasPathwidthAtMost.vertexSeparation (h : HasPathwidthAtMost G k) :
    HasVertexSeparationAtMost G k := by
  classical
  obtain ⟨m, bags, dec, bound⟩ := h
  have first_exists (v : V) :
      ∃ i, v ∈ bags i ∧ ∀ j, v ∈ bags j → i ≤ j := by
    let s := Finset.univ.filter fun i => v ∈ bags i
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := dec.cover v
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image id hs
    exact ⟨i, (Finset.mem_filter.mp hi).2, fun j hj =>
      hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
  choose first hfirst hmin using first_exists
  let e₀ := (Fintype.equivFin V).symm
  let e := (Tuple.sort (first ∘ e₀)).trans e₀
  have sorted : Monotone (first ∘ e) := Tuple.monotone_sort (first ∘ e₀)
  refine ⟨Fintype.card V, e, fun t => ?_⟩
  by_cases ht : t < Fintype.card V
  · let i : Fin (Fintype.card V) := ⟨t, ht⟩
    -- Each boundary vertex must still be present when the next vertex enters.
    have hsub : prefixBoundary G e t ⊂ bags (first (e i)) := by
      constructor
      · intro v hv
        obtain ⟨hv, w, hvw, hw⟩ := mem_prefixBoundary.mp hv
        obtain ⟨j, hjv, hjw⟩ := dec.edge hvw
        have hvi : first v ≤ first (e i) := by
          have hle : e.symm v ≤ i := Fin.le_def.mpr hv.le
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using sorted hle
        have hiw : first (e i) ≤ first w := by
          have hle : i ≤ e.symm w := Fin.le_def.mpr hw
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using sorted hle
        exact dec.interval hvi (hiw.trans (hmin w j hjw)) (hfirst v) hjv
      · intro hback
        have hlt := (mem_prefixBoundary.mp (hback (hfirst (e i)))).1
        rw [Equiv.symm_apply_apply] at hlt
        exact Nat.lt_irrefl t hlt
    exact Nat.le_of_lt_succ ((Finset.card_lt_card hsub).trans_le (bound _))
  · have he : prefixBoundary G e t = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨_, w, _, hw⟩ := mem_prefixBoundary.mp hv
      exact ht (hw.trans_lt (e.symm w).isLt)
    simp [he]

/-- Before processing vertex `e i`, put it in a bag with all vertices
that have a neighbor still to come. -/
noncomputable def separationBags (G : SimpleGraph V) (e : Fin n ≃ V) (i : Fin n) :
    Finset V := by
  classical
  exact insert (e i) (prefixBoundary G e i.val)

theorem mem_separationBags {e : Fin n ≃ V} {i : Fin n} {v : V} :
    v ∈ separationBags G e i ↔ e.symm v = i ∨ v ∈ prefixBoundary G e i.val := by
  classical
  simp only [separationBags, Finset.mem_insert, Equiv.symm_apply_eq]

/-- The later endpoint of each edge supplies its common bag. A vertex
already processed stays in the bags for as long as it has a later neighbor. -/
theorem isPathDecomposition_separationBags (G : SimpleGraph V) (e : Fin n ≃ V) :
    IsPathDecomposition G (separationBags G e) := by
  have own (v : V) : v ∈ separationBags G e (e.symm v) :=
    mem_separationBags.mpr (Or.inl rfl)
  have early {v w : V} (adj : G.Adj v w) (hle : e.symm v ≤ e.symm w) :
      v ∈ separationBags G e (e.symm w) := by
    rcases hle.eq_or_lt with he | hlt
    · exact mem_separationBags.mpr (Or.inl he)
    · exact mem_separationBags.mpr
        (Or.inr (mem_prefixBoundary.mpr ⟨hlt, w, adj, le_rfl⟩))
  constructor
  · exact fun v => ⟨e.symm v, own v⟩
  · intro v w adj
    rcases le_total (e.symm v) (e.symm w) with hvw | hwv
    · exact ⟨e.symm w, early adj hvw, own w⟩
    · exact ⟨e.symm v, own v, early adj.symm hwv⟩
  · intro v i j l hij hjl hi hl
    have hvi : e.symm v ≤ i := by
      rcases mem_separationBags.mp hi with he | hb
      · exact he.le
      · exact Fin.le_def.mpr (mem_prefixBoundary.mp hb).1.le
    apply mem_separationBags.mpr
    rcases (hvi.trans hij).eq_or_lt with he | hlt
    · exact Or.inl he
    rcases mem_separationBags.mp hl with he | hb
    · exact False.elim ((hlt.trans_le hjl).ne he)
    · obtain ⟨_, w, adj, hw⟩ := mem_prefixBoundary.mp hb
      exact Or.inr (mem_prefixBoundary.mpr ⟨hlt, w, adj, (Fin.le_def.mp hjl).trans hw⟩)

theorem HasVertexSeparationAtMost.pathwidth (h : HasVertexSeparationAtMost G k) :
    HasPathwidthAtMost G k := by
  classical
  obtain ⟨n, e, bound⟩ := h
  refine ⟨n, separationBags G e, isPathDecomposition_separationBags G e, fun i => ?_⟩
  exact (Finset.card_insert_le (e i) (prefixBoundary G e i.val)).trans
    (Nat.add_le_add_right (bound i.val) 1)

/-- A finite graph has pathwidth at most `k` exactly when some ordering
keeps at most `k` processed vertices with an unprocessed neighbor. -/
theorem pathwidth_iff_vertexSeparation (G : SimpleGraph V) (k : ℕ) :
    HasPathwidthAtMost G k ↔ HasVertexSeparationAtMost G k :=
  ⟨HasPathwidthAtMost.vertexSeparation, HasVertexSeparationAtMost.pathwidth⟩

end BDR

