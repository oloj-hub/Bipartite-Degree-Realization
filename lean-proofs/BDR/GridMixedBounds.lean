import BDR.GridMixed
import BDR.GridHighPath

/-!
# Capacities on the ordered tree

The minimum grouped gain occurs at the anchor. Both endpoints of the
root and both endpoints of the anchor obey the strong ratio bound.
Every other edge needs just the ratio of child gain to parent count.
-/

noncomputable section
namespace BDR.Sharp.GridBranches.Mixed

open Trajectory.HighConfig

variable {n H q T P R : ℕ} {G : MarkedGrid n H q} {s : Shape} (W : Mixed G T P R s)

def visit (v : s.Vertex) := superVisit T (W.block v) (W.label v.val).row
def row (v : s.Vertex) := (W.label v.val).row + 1
def lo (v : s.Vertex) := (W.sample v).R.panelLo (W.label v.val).row
def hi (v : s.Vertex) := (W.sample v).R.panelHi (W.label v.val).row
def κ := Trajectory.HighConfig.capacity s.source s.target W.p W.N
def σ := alternating W.row

def least (e : s.Edge) : s.Vertex :=
  if W.p (s.source e) ≤ W.p (s.target e) then s.source e else s.target e

def o := W.least s.anchorEdge
def w := W.least s.rootEdge

theorem endpoints (e : s.Edge) : W.least e = s.source e ∨ W.least e = s.target e := by
  unfold least
  split <;> simp

theorem minimum (e : s.Edge) : W.p (W.least e) = min (W.p (s.source e)) (W.p (s.target e)) := by
  unfold least
  split <;> omega

theorem anchor_bounds :
    2^P ≤ W.p W.o ∧ W.p W.o ≤ 2^(T/10+P) := by
  have h := W.bounds.low
  have l := W.gain (s.source s.anchorEdge)
  have r := W.gain (s.target s.anchorEdge)
  rw [s.anchor_left] at l
  rw [s.anchor_right] at r
  rw [o,minimum,Nat.pow_add]
  have le (a b : ℕ) (h : a ≤ b) : 2^a ≤ 2^b := Nat.pow_le_pow_right (by decide) h
  refine ⟨le_min ((le _ _ (by omega)).trans l.1) ((le _ _ (by omega)).trans r.1),?_⟩
  rcases min_choice (W.label (s.a-1)).U (W.label s.a).U with h'|h'
  · rw [h'.symm.trans h] at l
    exact (min_le_left _ _).trans l.2
  · rw [h'.symm.trans h] at r
    exact (min_le_right _ _).trans r.2

theorem min_gain (v : s.Vertex) : W.p W.o ≤ W.p v := by
  by_cases h : v.val = s.a-1
  · have eq : v = s.source s.anchorEdge := Fin.ext (h.trans s.anchor_left.symm)
    rw [eq,o,minimum]
    exact min_le_left _ _
  by_cases h' : v.val = s.a
  · have eq : v = s.target s.anchorEdge := Fin.ext (h'.trans s.anchor_right.symm)
    rw [eq,o,minimum]
    exact min_le_right _ _
  have := (W.bounds.high _ (Nat.le_of_lt_succ v.isLt) h h').1
  exact W.anchor_bounds.2.trans
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans (W.gain v).1)

theorem actual_edge (e : s.Edge) :
    (W.label (s.source e).val).Edge T (W.label (s.target e).val) :=
  W.bounds.edge (e.val+1) (Nat.succ_pos _) e.isLt

theorem actual_anchor :
    (W.label (s.source s.anchorEdge).val).Strong T R (W.label (s.target s.anchorEdge).val) := by
  rw [s.anchor_left,s.anchor_right]
  exact W.bounds.anchor

theorem actual_root :
    (W.label (s.source s.rootEdge).val).Strong T R (W.label (s.target s.rootEdge).val) := by
  rw [s.root_left]
  exact W.bounds.root

private theorem ratio (v : s.Vertex) {a : ℕ} (h : a+T/10 ≤ R + (W.label v.val).N) :
    2^a ≤ 2^R * W.N v := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := T/10))
  rw [← Nat.pow_add,Nat.mul_assoc,Nat.mul_comm (W.N v)]
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_left _ (W.count v)

theorem ratio_real {v w : s.Vertex}
    (h : T/10 + (W.label v.val).U + T/10 ≤ R + (W.label w.val).N) :
    (W.p v : ℝ) ≤ 2^R * W.N w := by
  have up := (W.gain v).2
  rw [← Nat.pow_add] at up
  exact_mod_cast up.trans (W.ratio w h)

theorem count_floor (wide : 2*T ≤ R) (v : s.Vertex) :
    (W.p W.o : ℝ) ≤ 2^R * W.N v := by
  by_cases h : v.val = s.a-1
  · have eq : v = s.source s.anchorEdge := Fin.ext (h.trans s.anchor_left.symm)
    rw [eq]
    apply le_trans (b := (W.p (s.target s.anchorEdge) : ℝ))
    · exact_mod_cast W.min_gain _
    have := W.actual_anchor.2
    exact W.ratio_real (by omega)
  by_cases h' : v.val = s.a
  · have eq : v = s.target s.anchorEdge := Fin.ext (h'.trans s.anchor_right.symm)
    rw [eq]
    apply le_trans (b := (W.p (s.source s.anchorEdge) : ℝ))
    · exact_mod_cast W.min_gain _
    have := W.actual_anchor.1
    exact W.ratio_real (by omega)
  have := (W.bounds.high _ (Nat.le_of_lt_succ v.isLt) h h').2
  exact_mod_cast W.anchor_bounds.2.trans (W.ratio v (by omega))

theorem capacity_bound (wide : 2*T ≤ R) (e : s.Edge) :
    (W.p W.o : ℝ) * W.p (s.target e) ≤ 2^R * W.κ e := by
  have := (W.actual_edge e).2
  exact forward_cap (one_le_pow₀ (by norm_num)) (by exact_mod_cast W.min_gain _)
    (W.count_floor wide _) (W.ratio_real (by omega))

theorem strong_loss (e : s.Edge)
    (h : (W.label (s.source e).val).Strong T R (W.label (s.target e).val)) :
    (W.p (s.source e) : ℝ) * W.p (s.target e) ≤ 2^R * W.κ e := by
  unfold Raw.Strong at h
  exact forward_cap (one_le_pow₀ (by norm_num)) le_rfl
    (W.ratio_real (by omega)) (W.ratio_real (by omega))

theorem size_floor : ((2:ℝ)^R)^1000 ≤ W.p W.o := by
  rw [← pow_mul,mul_comm R]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) W.bounds.scale).trans W.anchor_bounds.1

theorem root_capacity : ((2:ℝ)^R)^3 * W.p 0 ≤ W.κ s.rootEdge := by
  have one : (1:ℝ) ≤ 2^R := one_le_pow₀ (by norm_num)
  have low := (pow_le_pow_right₀ one (show 4 ≤ 1000 by decide)).trans W.size_floor
  have bound : ((2:ℝ)^R)^4 ≤ W.p (s.target s.rootEdge) :=
    low.trans (by exact_mod_cast W.min_gain _)
  have root := W.strong_loss _ W.actual_root
  rw [s.root_left] at root
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^R)
  rw [← mul_assoc,← pow_succ',mul_comm]
  exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans root

theorem allowance (large : 4096 ≤ T) (wide : 2*T ≤ R) : 64 ≤ (2:ℝ)^R :=
  (show (64:ℝ) ≤ 2^6 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))

private theorem max_exp (large : 4096 ≤ T) (wide : 2*T ≤ R) :
    T^3 + 8*T ≤ 2^R := by
  have h : T^3+8*T ≤ 2^(2*T) := by
    have ht : 8 ≤ T := by omega
    clear large wide
    induction T,ht using Nat.le_induction with
    | base => decide
    | succ t h ih =>
      rw [Nat.mul_succ 2, Nat.pow_add]
      have := Nat.pow_le_pow_left (show 2*(t+1) ≤ 3*t by omega) 3
      rw [Nat.mul_pow _ (t+1),Nat.mul_pow _ t] at this
      omega
  exact h.trans (Nat.pow_le_pow_right (by decide) wide)

include W in
theorem size_bound (large : 4096 ≤ T) (wide : 2*T ≤ R) :
    (Fintype.card s.Edge : ℝ) ≤ 2^R := by
  have h := max_exp large wide
  have := W.bounds.size
  have h' : Fintype.card s.Edge ≤ 2^R := by rw [Fintype.card_fin]; omega
  exact_mod_cast h'

theorem max_gain (large : 4096 ≤ T) (wide : 2*T ≤ R) (v : s.Vertex) :
    W.p v ≤ 2 ^ ⌈(2:ℝ)^R⌉₊ := by
  have h := max_exp large wide
  have := (W.raw v).2.1
  have upper := (W.gain v).2
  rw [← Nat.pow_add] at upper
  have le : 2^R ≤ ⌈(2:ℝ)^R⌉₊ := by exact_mod_cast Nat.le_ceil ((2:ℝ)^R)
  exact upper.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem orientation :
    Orientation s.source s.target s.rootEdge 0 W.row ∅ := by
  refine ⟨?_,by simp [Shape.Vertex,Shape.Edge],s.forward,?_⟩
  · intro e
    have h := (W.actual_edge e).1
    unfold GridGrowth.Neighbors at h
    unfold row
    omega
  · intro p init _
    rw [s.root_left] at init
    exact ⟨0,Nat.zero_le _,init⟩

def full (large : 4096 ≤ T) (wide : 2*T ≤ R) :
    GridSetup s.source s.target W.p W.κ ((2:ℝ)^R) (W.p W.o) s.rootEdge W.σ :=
  setup W.orientation (allowance large wide)
    ((pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide)).trans W.size_floor)
    (W.size_bound large wide) (W.max_gain large wide) (fun u => by exact_mod_cast W.min_gain u)
    (W.capacity_bound wide) (W.strong_loss _ W.actual_root) (by simp)

end BDR.Sharp.GridBranches.Mixed
