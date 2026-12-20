import BDR.GridMixedBounds

/-!
# The exchange problem for a mixed tree

The first edge of the first arm is the entire suffix. The sequence
of small corrections may lie at either endpoint of this edge. Its
capacity gives the variation bound from each endpoint to the other.
-/

noncomputable section
namespace BDR.Sharp.GridBranches.Mixed

open Trajectory.HighConfig

variable {n H q T P R : ℕ} {G : MarkedGrid n H q} {s : Shape} (W : Mixed G T P R s)

def endpoint (s : Shape) (b : Bool) : s.Vertex :=
  if b then s.target s.rootEdge else s.source s.rootEdge

theorem endpoint_injective (s : Shape) : Function.Injective (endpoint s) := by
  have ne : s.source s.rootEdge ≠ s.target s.rootEdge := by
    rw [s.root_left]
    intro h
    have h' : 0 = (1:ℕ) := congrArg Fin.val h
    contradiction
  intro a b eq
  cases a <;> cases b <;> simp [endpoint, ne, Ne.symm ne] at eq ⊢

def suffix : GridSuffix s.source s.target W.p W.κ s.rootEdge W.σ
    (fun _ : Unit => false) (fun _ => true) (W.p ∘ endpoint s)
    (fun _ => W.κ s.rootEdge) () (W.σ ∘ endpoint s) where
  vertex := ⟨endpoint s, endpoint_injective s⟩
  edge := ⟨fun _ => s.rootEdge, fun i j _ => Subsingleton.elim i j⟩
  left := fun _ => rfl
  right := fun _ => rfl
  gain := fun _ => rfl
  sign := fun _ => rfl
  cap := fun _ => rfl
  dist := rfl

theorem tail_orientation :
    Orientation (fun _ : Unit => false) (fun _ => true) () false (W.row ∘ endpoint s) ∅ := by
  refine ⟨fun _ => W.orientation.adjacent s.rootEdge, by simp, ?_, ?_⟩
  · intro p start step b
    cases b
    · exact start
    · exact step () start
  · exact fun _ start _ => ⟨0,Nat.zero_le _,start⟩

theorem tail_min (v : Bool) : W.p W.w ≤ W.p (endpoint s v) := by
  rw [w, minimum]
  cases v
  · exact min_le_left _ _
  · exact min_le_right _ _

def tail_setup (large : 4096 ≤ T) (wide : 2*T ≤ R) :
    GridSetup (fun _ : Unit => false) (fun _ => true) (W.p ∘ endpoint s)
      (fun _ => W.κ s.rootEdge) ((2:ℝ)^R) (W.p W.w) () (W.σ ∘ endpoint s) := by
  refine setup (N := W.N ∘ endpoint s) (p := W.p ∘ endpoint s) W.tail_orientation
    (allowance large wide)
    ((W.full large wide).ha.trans (by exact_mod_cast W.min_gain W.w))
    ?_ (fun v => W.max_gain large wide _) (fun v => by exact_mod_cast W.tail_min v)
    ?_ (W.strong_loss _ W.actual_root) (by simp)
  · simpa using (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := R))
  · intro i
    have h : (W.p W.w : ℝ) ≤ W.p (s.source s.rootEdge) := by exact_mod_cast W.tail_min false
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (W.strong_loss _ W.actual_root)

theorem sequences (large : 4096 ≤ T) (hq : 2^(3000*T) ≤ q)
    (v : s.Vertex) (signs : (W.label v.val).RootSigns (W.sample v).A P R) :
    GridSequences W.σ v ((2:ℝ)^R) 1 ((2:ℝ)^(P-400*R)) (Available G W.row W.lo W.hi) := by
  obtain ⟨m,e,both,len,cost,_,_⟩ := signs
  have rowok : (W.label v.val).row+1 < H := by
    have := (W.sample v).A.rows
    have := (W.raw v).1
    omega
  unfold HeightArray.stock at both
  rw [(W.sample v).root] at both
  refine (W.sample v).R.sequences (by omega) hq (alternating_sign W.row v) rowok rfl rfl rfl both ?_ ?_
  · rw [mul_one,← pow_mul,mul_comm R]
    exact pow_le_pow_right₀ (by norm_num) len
  · exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem rootSequences (large : 4096 ≤ T) (hq : 2^(3000*T) ≤ q) :
    ∃ v : Bool, GridSequences W.σ (W.suffix.vertex v) ((2:ℝ)^R) 1 ((2:ℝ)^(P-400*R))
      (Available G W.row W.lo W.hi) := by
  rcases W.signs with h|h
  · refine ⟨false,?_⟩
    have eq : W.suffix.vertex false = 0 := s.root_left
    rw [eq]
    exact W.sequences large hq 0 h
  · exact ⟨true,W.sequences large hq _ h⟩

theorem reach (b : Bool) :
    GridReach s.source s.target {s.rootEdge} (endpoint s b) W.w := by
  intro p start step
  have iff := step s.rootEdge (by simp)
  rcases W.endpoints s.rootEdge with left|right
  · rw [w,left]
    cases b
    · exact start
    · exact iff.mpr start
  · rw [w,right]
    cases b
    · exact iff.mp start
    · exact start

theorem path_start : GridReach s.source s.target {s.rootEdge} 0 W.w := by
  have h := W.reach false
  change GridReach _ _ _ (s.source s.rootEdge) W.w at h
  rw [s.root_left] at h
  exact h

def problem (large : 4096 ≤ T) (wide : 2*T ≤ R) (v : Bool)
    (seq : GridSequences W.σ (W.suffix.vertex v) ((2:ℝ)^R) 1 ((2:ℝ)^(P-400*R))
      (Available G W.row W.lo W.hi)) :
    GridProblem W.suffix W.N ((2:ℝ)^R) ((2:ℝ)^R) (W.p W.o) (W.p W.w)
      1 ((2:ℝ)^(P-400*R)) W.o v (Available G W.row W.lo W.hi) := by
  refine {
    full := W.full large wide
    suffix := W.tail_setup large wide
    supply := supply_bounds s.degree
    hC := allowance large wide
    hCB := le_rfl
    hD := le_rfl
    hDX := one_le_pow₀ (by norm_num)
    hP := ?_
    hPQ := by exact_mod_cast W.min_gain W.w
    j := s.anchorEdge
    ho := W.endpoints _
    hpo := rfl
    loss := W.strong_loss _ W.actual_anchor
    w := W.w
    hw := rfl
    hroot := ?_
    path := {s.rootEdge}
    cap := ?_
    root_reach := W.path_start
    vertex_reach := W.reach v
    zero := available_zero _ _ _ _
    cost := ?_
    sequences := seq
  }
  · rw [← pow_mul,← pow_add]
    have := W.bounds.scale
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show R*100+(P-400*R) ≤ P by omega)).trans W.anchor_bounds.1
  · change (W.p W.w : ℝ) ≤ W.p 0
    have h : W.p W.w ≤ W.p (s.source s.rootEdge) := W.tail_min false
    rw [s.root_left] at h
    exact_mod_cast h
  · intro i hi
    rw [Finset.mem_singleton.mp hi]
    exact W.root_capacity
  · intro e b ok u
    obtain ⟨A,ha⟩ := ok u
    have c := ha.suffix_bound 0
    rw [ha.gain_eq,A.profile_zero,sub_zero] at c
    exact c

theorem failure (large : 4096 ≤ T) (wide : 2*T ≤ R) (hq : 2^(3000*T) ≤ q)
    (no : ¬ G.HasExchange) :
    ∃ v : Bool, ∃ θ, GridFailure s.source s.target W.p W.κ W.σ ((2:ℝ)^R) ((2:ℝ)^R)
      (W.p W.o) (W.p W.w) 1 W.o (W.suffix.vertex v) (Available G W.row W.lo W.hi) θ := by
  obtain ⟨v,seq⟩ := W.rootSequences large hq
  refine ⟨v,(W.problem large wide v seq).failure ?_⟩
  intro e b av tr
  exact no (realize_trade W.visit W.frame W.sep W.edges (one_le_pow₀ (by norm_num)) av tr)

theorem failure_tree (large : 4096 ≤ T) (wide : 2*T ≤ R) (hq : 2^(3000*T) ≤ q)
    (no : ¬ G.HasExchange) :
    ∃ v : Bool, ∃ θ,
      ∃ tree : GridTreeData s.source s.target W.p W.κ (2^R : ℕ) (W.p W.o) s.rootEdge W.σ,
        tree.root = 0 ∧
        GridFailure s.source s.target W.p W.κ W.σ (2^R : ℕ) (2^R : ℕ)
          (W.p W.o) (W.p W.w) 1 W.o (W.suffix.vertex v) (Available G W.row W.lo W.hi) θ := by
  obtain ⟨v,θ,f⟩ := W.failure large wide hq no
  have contra : ¬ GridTrade s.source s.target W.p W.N ((2:ℝ)^R) (fun _ => 0) (fun _ => 0) := by
    intro tr
    exact no (realize_trade W.visit W.frame W.sep W.edges (one_le_pow₀ (by norm_num))
      (available_zero G W.row W.lo W.hi) tr)
  have eq : ((2^R : ℕ) : ℝ) = (2:ℝ)^R := by push_cast; rfl
  rw [eq]
  exact ⟨v,θ,(W.full large wide).tree (supply_bounds s.degree) contra,rfl,f⟩

/-- The packet test has enough scales at one terminal. The exponent
R is rounded up to a whole number of units of size T. -/
theorem packet_diffs (large : 4096 ≤ T) (wide : 2*T ≤ R) (small : 1000000*R ≤ T*T)
    {X : ℕ} (u : Fin (T/30) → ℕ)
    (scales : ∀ i, G.PacketScale W.row W.lo W.hi T s.thirdEnd (u i))
    (sep : ∀ i j, i < j → u i + T ≤ u j) (top : ∀ i, u i ≤ X) :
    GridDifferences W.σ (↑(2^R:ℕ):ℝ) ((2:ℝ)^(T+X)) ((2:ℝ)^(T+X))
      (Available G W.row W.lo W.hi) := by
  have count : 100*(R/T+1) ≤ T/30 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 30)).mpr
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < T)
    rw [Nat.mul_right_comm _ 30 T,Nat.mul_assoc 100,Nat.succ_mul (R/T) T]
    have := Nat.div_mul_le_self R T
    omega
  refine MarkedGrid.differences_of_scales (ρ := R/T+1) (Z := X)
    (by omega) (Nat.succ_pos _) count (by omega) (by positivity) ?_ le_rfl le_rfl
    (alternating_sign W.row) (fun _ => s.thirdEnd) u scales sep top
  rw [← pow_mul]
  push_cast
  exact pow_le_pow_right₀ (by norm_num) (Nat.lt_mul_div_succ R (by omega : 0 < T)).le

end BDR.Sharp.GridBranches.Mixed

namespace BDR.Sharp.GridBranches.Shape

theorem distinct_ends (s : Shape) : s.secondEnd ≠ s.thirdEnd := by
  intro eq
  have := s.hc
  have : s.a+s.b = s.a+s.b+s.c := congrArg Fin.val eq
  omega

theorem third_incoming (s : Shape) : ∃ j, s.target j = s.thirdEnd := by
  have pos : 0 < s.size := by have := s.ha; unfold size; omega
  refine ⟨⟨s.size-1,by omega⟩,Fin.ext ?_⟩
  change s.size-1+1 = s.size
  omega

end BDR.Sharp.GridBranches.Shape
