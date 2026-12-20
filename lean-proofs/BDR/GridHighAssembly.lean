import BDR.GridHighLabels
import BDR.GridHighShape

/-!
# From the ordered labels to a high-path exchange

The minimum gain on the high path controls the suffix. The minimum
on the two extra vertices controls the whole tree. Every suffix vertex
has a neighboring path edge towards the start of the high path, giving
the required predecessor estimate for its supply.
-/

namespace BDR.Sharp.Trajectory.HighConfig
open Shape

variable {n H q T : ℕ} {G : MarkedGrid n H q}
    {h row high : ℕ → ℕ} {pair : ℕ → Finset ℕ} {S I : Finset ℕ}
    {Z : HighConfig h row high pair S I} {P : Plan}

namespace Ordered

private theorem parent_edge (W : Ordered Z P T G)
    (a : Fin (P.len+1)) (ha : a.val = P.a) (i : F P.len) :
    (W.visit (Shape.L a i).val).Edge (W.visit (R i).val) ∨
      (W.visit (R i).val).Edge (W.visit (Shape.L a i).val) := by
  have e := W.edges (i.val+1) (by omega) (by omega)
  have eq : (Shape.L a i).val = P.parent (i.val+1) := by
    unfold Shape.L Plan.parent
    split <;> simp_all
  rw [eq]
  exact e

private theorem anchor_minimum (W : Ordered Z P T G) (est : Estimates W)
    (a : Fin (P.len+1)) (j : F P.len) (hj : j.val = P.len+1) :
    ∃ o : U P.len, (o = Shape.L a j ∨ o = R j) ∧ ∀ u : U P.len, W.p o.val ≤ W.p u.val := by
  have hl : (Shape.L a j).val = P.len+1 := by simp [Shape.L, hj]
  have hr : (R j).val = P.len+2 := by simp [R, hj]
  have key (u : U P.len) : W.p (Shape.L a j).val ≤ W.p u.val ∨ W.p (R j).val ≤ W.p u.val := by
    rw [hl,hr]
    by_cases hi : u.val ≤ P.len
    · exact Or.inl (est.large _ hi)
    rcases (show u.val = P.len+1 ∨ u.val = P.len+2 by omega) with e | e <;> simp [e]
  rcases le_total (W.p (Shape.L a j).val) (W.p (R j).val) with hle | hge
  · exact ⟨_, Or.inl rfl, fun u => (key u).elim id hle.trans⟩
  · exact ⟨_, Or.inr rfl, fun u => (key u).elim hge.trans id⟩

set_option maxHeartbeats 800000 in
theorem exchange (W : Ordered Z P T G) (ht : 4096 ≤ T) (est : Estimates W) :
    G.HasExchange := by
  have valid := W.valid
  have hs := valid.suffix.le
  let a : Fin (P.len+1) := ⟨P.a, Nat.lt_succ_of_le valid.attach⟩
  let j : F P.len := ⟨P.len+1, by omega⟩
  let d : Fin P.s := ⟨P.d, valid.distinguished⟩
  let v : Fin (P.s+1) := ⟨P.v, Nat.lt_succ_of_le valid.sign⟩
  let p := fun u : U P.len => W.p u.val
  let N := fun u : U P.len => W.N u.val
  let levels := fun u : U P.len => (W.visit u.val).row
  have lj : (Shape.L a j).val = P.len+1 := by simp [Shape.L, j]
  have rj : (R j).val = P.len+2 := rfl
  have edges := W.parent_edge a rfl
  have adj (i : F P.len) :
      levels (Shape.L a i)+1 = levels (R i) ∨ levels (R i)+1 = levels (Shape.L a i) :=
    (edges i).imp And.left And.left
  obtain ⟨o, low, minimum⟩ := W.anchor_minimum est a j rfl
  obtain ⟨w, hw, least⟩ := min_vertex p
  have signReach : (Shape.vertex hs v).val ≤ P.len := valid.sign.trans hs
  have pathL (i : F P.len) (hi : i ∈ path P.len) : (Shape.L a i).val = i.val := by
    rw [left_path a hi]; rfl
  suffices Z.Placement T G (U P.len) (F P.len) (Fin (P.s+1)) (Fin P.s) from
    this.exchange W.inc (by omega) W.gap
  refine {
    visit := fun u => W.visit u.val
    lo := fun u => W.lo u.val
    hi := fun u => W.hi u.val
    p := p
    N := N
    L := Shape.L a
    R := R
    L' := Fin.castSucc
    R' := Fin.succ
    p' := fun u => p (Shape.vertex hs u)
    N' := fun u => N (Shape.vertex hs u)
    levels' := fun u => levels (Shape.vertex hs u)
    j := j
    d := Shape.edge hs d
    d' := d
    root := 0
    root' := 0
    o := o
    w := w
    v := v
    path := path P.len
    afterD := afterD hs d
    afterD' := afterD' d
    shape := shape a hs d levels adj
    shape' := shape' a hs d levels adj
    suffix := suffix a hs d p N levels
    rootEq := rfl
    onPath := onPath hs
    onReturn := onReturn hs d
    frame := fun u => W.frame u.val u.isLt
    sep := fun u v ne => W.sep _ _ u.isLt v.isLt (fun h => ne (Fin.ext h))
    edges := edges
    degree := degree a
    size := by simpa only [F, Fintype.card_fin] using est.size
    upper := fun u => est.upper _ u.isLt
    minimum := minimum
    low := low
    anchorLarge := est.lower _ o.isLt
    anchorSmall := ?_
    pathMin := ?_
    rootMin := least 0 (Nat.zero_le _)
    suffixMin := ?_
    pathTest := ?_
    predecessor := ?_
    terminal := est.terminal
    returning := ?_
    anchorTest := ?_
    special := ?_
    attach := ?_
    reachRoot := reach a (Nat.zero_le _) hw
    reachSign := reach a signReach hw
    panel := W.panel
    signLeft := W.signLeft
    signRight := W.signRight
    signs := by rw [← valid.hSigns, ← valid.hSize]; exact W.signs
    bins := W.bins
    many := by rw [← valid.hPackets]; exact W.many
    few := W.few
    packets := ?_
  }
  · apply le_trans _ est.anchorSmall
    have e := minimum (Shape.L a j)
    rw [lj] at e
    exact_mod_cast e
  · intro i hi
    have lt := (mem_path i).mp hi
    exact ⟨least _ (by rw [pathL i hi]; exact lt.le), least _ (show i.val+1 ≤ P.len from lt)⟩
  · intro u
    exact least _ (show u.val ≤ P.len from (Nat.le_of_lt_succ u.isLt).trans hs)
  · intro i hi
    have e := est.pathTest i.val ((mem_path i).mp hi)
    have hl := pathL i hi
    refine ⟨?_, e.gainRight, ?_, e.countRight, ?_⟩
    · unfold p
      rw [hl]
      exact e.gainLeft
    · unfold N
      rw [hl]
      exact e.countLeft
    · unfold p N
      rw [hl]
      exact e.previous
  · intro i
    have hi : i.val+1 < P.len := lt_of_le_of_lt i.isLt valid.suffix
    have e := (est.pathTest (i.val+1) hi).previous
    have prev := least ⟨i.val+2, by omega⟩ (show i.val+2 ≤ P.len from hi)
    exact (Nat.cast_le.mpr prev).trans e
  · intro i hi
    have lt : i.val < P.d := (mem_afterD hs d i).mp hi
    have hl := pathL i ((mem_path _).mpr ((lt.trans valid.distinguished).trans valid.suffix))
    have cmp := least ⟨P.qpos, by have := valid.refPos; omega⟩ valid.refPos
    unfold capacity cap p N
    rw [hl]
    exact est.returnCap i.val w.val lt cmp
  · unfold capacity cap p N
    rw [lj, rj]
    exact est.anchorLoss
  · unfold capacity cap p N
    rw [pathL _ (onPath hs d)]
    exact est.loss
  · intro i hi ne
    have ge : P.len ≤ i.val := le_of_not_gt (mt ((mem_path _).mpr) hi)
    have hne : i.val ≠ P.len+1 := fun e => ne (Fin.ext e)
    have eq : i.val = P.len := by omega
    have hl : (Shape.L a i).val = P.a := by simp [Shape.L, eq, a]
    have hr : (R i).val = P.len+1 := by simp [R, eq]
    refine ⟨Fin.ext (hr.trans lj.symm), ?_⟩
    unfold p N
    rw [hl, hr]
    exact est.attach
  · intro b hb
    obtain ⟨i, u, hi, hu, he, hp⟩ := W.packets b hb
    exact ⟨⟨i,hi⟩, u, hu.trans_eq valid.hCutoff, he, hp⟩

end Ordered
end BDR.Sharp.Trajectory.HighConfig
