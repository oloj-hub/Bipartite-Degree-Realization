import BDR.GridBranchTree
import BDR.GridSample
import BDR.GridPrimary

namespace BDR.Sharp.GridBranches

variable {n H q : ℕ}

/-- The label at each vertex comes from its own representative.
Grouping inside that superblock produces one frame with gain p. -/
structure Mixed (G : MarkedGrid n H q) (T P R : ℕ) (s : Shape) where
  label : ℕ → Raw
  bounds : s.Bounds T P R label
  p : s.Vertex → ℕ
  N : s.Vertex → ℕ
  block : s.Vertex → ℕ
  sample : ∀ v, Sample G T (block v)
  raw : ∀ v, (label v.val).Present (sample v).A
  signs : (label 0).RootSigns (sample 0).A P R ∨
    (label 1).RootSigns (sample (s.target s.rootEdge)).A P R
  frame : ∀ v, Frame G (superVisit T (block v) (label v.val).row)
    ((sample v).R.panelLo (label v.val).row) ((sample v).R.panelHi (label v.val).row) (p v) (N v)
  sep : ∀ v w, v ≠ w → (superVisit T (block v) (label v.val).row).Separated
    (superVisit T (block w) (label w.val).row)
  edges : ∀ e, let v := s.source e
               let w := s.target e
               (superVisit T (block v) (label v.val).row).Edge (superVisit T (block w) (label w.val).row) ∨
               (superVisit T (block w) (label w.val).row).Edge (superVisit T (block v) (label v.val).row)
  gain : ∀ v, 2^(label v.val).U ≤ p v ∧ p v ≤ 2^(T/10)*2^(label v.val).U
  count : ∀ v, 2^(label v.val).N ≤ 2^(T/10)*N v

end BDR.Sharp.GridBranches
