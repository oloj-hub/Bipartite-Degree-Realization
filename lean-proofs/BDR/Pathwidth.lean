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

end BDR
