import BDR.GridHighPath

/-!
# The high path with two anchor edges

The terminal vertex has index zero. Path indices increase towards the
first high visit. Edge H attaches the two extra vertices to a selected
path vertex and edge H+1 joins them. The suffix is an initial segment
in this indexing.
-/

namespace BDR.Sharp.Trajectory.HighConfig.Shape
open Finset

abbrev U (H : ℕ) := Fin (H+3)
abbrev F (H : ℕ) := Fin (H+2)

variable {H s : ℕ}

def L (a : Fin (H+1)) (i : F H) : U H :=
  if i.val = H then a.castSucc.castSucc else i.castSucc

abbrev R (i : F H) : U H := i.succ

def path (H : ℕ) : Finset (F H) := univ.filter fun i => i.val < H
def vertex (hs : s ≤ H) : Fin (s+1) ↪ U H :=
  ⟨fun u => ⟨u.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (Fin.val : U H → ℕ) h)⟩
def edge (hs : s ≤ H) : Fin s ↪ F H :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (Fin.val : F H → ℕ) h)⟩

def afterD (_hs : s ≤ H) (d : Fin s) : Finset (F H) := univ.filter fun i => i.val < d.val
def afterD' (d : Fin s) : Finset (Fin s) := univ.filter fun i => i.val < d.val

variable (a : Fin (H+1)) (hs : s ≤ H) (d : Fin s)

@[simp] lemma vertex_val (u : Fin (s+1)) : (vertex hs u).val = u.val := rfl
@[simp] lemma edge_val (i : Fin s) : (edge hs i).val = i.val := rfl
@[simp] lemma mem_path (i : F H) : i ∈ path H ↔ i.val < H := by simp [path]
@[simp] lemma mem_afterD (i : F H) : i ∈ afterD hs d ↔ i.val < d.val := by simp [afterD]
@[simp] lemma mem_afterD' (i : Fin s) : i ∈ afterD' d ↔ i.val < d.val := by simp [afterD']

theorem onPath (i : Fin s) : edge hs i ∈ path H := by simp; omega
theorem onReturn (i : Fin s) (hi : i ∈ afterD' d) : edge hs i ∈ afterD hs d := by
  simpa using hi

theorem left_path {i : F H} (hi : i ∈ path H) : L a i = i.castSucc := by
  rw [L, if_neg ((mem_path i).mp hi).ne]

theorem left_edge (i : Fin s) : vertex hs i.castSucc = L a (edge hs i) := by
  rw [left_path a (onPath hs i)]; rfl

theorem right_edge (i : Fin s) : vertex hs i.succ = R (edge hs i) := rfl

def suffix (p N levels : U H → ℕ) :
    GridSuffix (L a) R p (capacity (L a) R p N) (edge hs d) (alternating levels)
      Fin.castSucc Fin.succ (fun u => p (vertex hs u))
      (capacity Fin.castSucc Fin.succ (fun u => p (vertex hs u)) (fun u => N (vertex hs u)))
      d (alternating fun u => levels (vertex hs u)) where
  vertex := vertex hs
  edge := edge hs
  left := left_edge a hs
  right := right_edge hs
  gain := fun _ => rfl
  sign := fun _ => rfl
  cap := fun i => by simp only [capacity, cap, left_edge a hs, right_edge hs]
  dist := rfl

/-- Only the attachment can give two outward edges, and every vertex
has at most one inward edge. -/
theorem degree (u : U H) : gridIncident (L a) R (fun _ => 1) u ≤ 3 := by
  have one : (univ.filter fun i : F H => i.castSucc = u).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => Fin.ext ?_
    exact congrArg (Fin.val : U H → ℕ)
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have two : (univ.filter fun i : F H => L a i = u).card ≤ 2 := by
    let attach : F H := ⟨H, by omega⟩
    apply le_trans (card_le_card (t := insert attach (univ.filter fun i : F H => i.castSucc = u))
      (by
        intro i hi
        have hx := (mem_filter.mp hi).2
        by_cases eq : i.val = H
        · exact mem_insert.mpr (.inl (Fin.ext eq))
        · rw [L, if_neg eq] at hx
          exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _, hx⟩))))
    exact (card_insert_le _ _).trans (by omega)
  have inward : (univ.filter fun i : F H => R i = u).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => Fin.succ_injective _
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  rw [gridIncident, sum_add_distrib, sum_boole, sum_boole]
  omega

theorem reach {u v : U H} (hu : u.val ≤ H) (hv : v.val ≤ H) :
    GridReach (L a) R (path H) u v := by
  intro P h step
  have all (x : U H) (hx : x.val ≤ H) : P 0 ↔ P x := by
    induction x using Fin.induction with
    | zero => exact Iff.rfl
    | succ i ih =>
      change i.val + 1 ≤ H at hx
      have hi : i ∈ path H := by rw [mem_path]; omega
      have e := step i hi
      rw [left_path a hi] at e
      exact (ih (show i.val ≤ H by omega)).trans e
  exact (all _ hv).mp ((all _ hu).mpr h)

theorem min_vertex (p : U H → ℕ) :
    ∃ w : U H, w.val ≤ H ∧ ∀ u : U H, u.val ≤ H → p w ≤ p u := by
  let A := univ.filter fun u : U H => u.val ≤ H
  obtain ⟨w, hw, least⟩ := A.exists_min_image p ⟨0, by simp [A]⟩
  exact ⟨w, (mem_filter.mp hw).2, fun u hu => least u (mem_filter.mpr ⟨mem_univ _, hu⟩)⟩

private theorem reverse_path (P : Fin (s+1) → ℕ → Prop) (start : P d.castSucc 0)
    (step : ∀ i ∈ afterD' d, ∀ j, P i.succ j → P i.castSucc (j+1)) :
    P 0 d.val := by
  have aux (i : Fin (s+1)) (j : ℕ) (eq : i.val + j = d.val) (cur : P i j) :
      P 0 d.val := by
    induction i using Fin.induction generalizing j with
    | zero =>
      have he : j = d.val := by simpa using eq
      rwa [he] at cur
    | succ i ih =>
      change i.val + 1 + j = d.val at eq
      have hi : i ∈ afterD' d := by rw [mem_afterD']; omega
      exact ih (j+1) (show i.val + (j+1) = d.val by omega) (step i hi j cur)
  exact aux d.castSucc 0 rfl start

theorem shape (levels : U H → ℕ)
    (adj : ∀ i, levels (L a i)+1 = levels (R i) ∨ levels (R i)+1 = levels (L a i)) :
    Orientation (L a) R (edge hs d) 0 levels (afterD hs d) := by
  refine ⟨adj, by simp [U, F], ?_, ?_⟩
  · intro P root step
    have pathP (x : U H) (hx : x.val ≤ H) : P x := by
      induction x using Fin.induction with
      | zero => exact root
      | succ i ih =>
        change i.val + 1 ≤ H at hx
        apply step i
        rw [left_path a ((mem_path i).mpr (by omega))]
        exact ih (show i.val ≤ H by omega)
    intro x
    induction x using Fin.induction with
    | zero => exact root
    | succ i ih =>
      apply step i
      unfold L
      split
      · exact pathP _ (show a.val ≤ H by omega)
      · exact ih
  · intro P start step
    refine ⟨d.val, by simp [F]; omega, ?_⟩
    apply reverse_path d (fun i => P (vertex hs i))
    · rw [left_edge]; exact start
    · intro i hi j hj
      rw [left_edge]
      exact step _ (onReturn hs d i hi) _ hj

theorem shape' (levels : U H → ℕ)
    (adj : ∀ i, levels (L a i)+1 = levels (R i) ∨ levels (R i)+1 = levels (L a i)) :
    Orientation Fin.castSucc Fin.succ d 0 (fun u => levels (vertex hs u)) (afterD' d) := by
  refine ⟨?_, by simp, ?_, ?_⟩
  · intro i
    simp only [left_edge a hs, right_edge hs]
    exact adj _
  · intro P root step x
    exact Fin.induction root step x
  · intro P start step
    exact ⟨d.val, by simp, reverse_path d P start step⟩

end BDR.Sharp.Trajectory.HighConfig.Shape
