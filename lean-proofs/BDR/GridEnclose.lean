import BDR.GridStocks

/-! # Primary gains enclosing the old groups -/

open Finset
namespace BDR.Sharp.HeightArray
open MarkedGrid

variable {n H q T : ℕ} {G : MarkedGrid n H q}
variable (A : HeightArray G T) {i j r k t : ℕ}

theorem time_le_level (hi : i < T^5) (ht : t ≤ 10*T) : t ≤ A.level i t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih => exact (ih (by omega)).trans_lt (A.times.step i hi i hi (by omega) (by omega) t ht)

private theorem early_scale (hi : i < T^5) (ht : t ≤ 5*T)
    (hr : 5*T + T/4 ≤ r) (hr' : r ≤ 12*T) (hk : k ≤ A.u i t) :
    2^k ≤ layerScale G T i (A.I r) := by
  have level : A.level i t ≤ r :=
    (A.times.bound _ hi t (by omega)).trans (by omega)
  have inc := A.nested level hr'
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans
  rw [(A.u_spec hi (by omega : t ≤ 10*T)).2.1]
  exact G.reversibleScale_mono _ _ inc.1 inc.2

/-- Use the positional exception bound at a single threshold. -/
private theorem spanning_level (lo : 0 < i) (hi : i+1 < T^5)
    (hk : k ≤ min (A.u i (5*T)) (A.mu i (5*T))) :
    ∃ r, 5*T + T/4 ≤ r ∧ r+1 ≤ 6*T ∧ 2^k ≤ layerScale G T i (A.I r) ∧
      ∃ a b : Fin (2^200), a < A.pick (r+1) ∧ A.pick (r+1) < b ∧
        2^k ≤ G.childScore T (A.I (r+1)) i a ∧
        2^k ≤ G.childScore T (A.I (r+1)) (i+2) b := by
  have ht := A.large
  obtain ⟨ki,kmu⟩ := le_min_iff.mp hk
  have cap := A.u_le_cube (by omega : i < T^5) (by omega : 5*T ≤ 10*T)
  have exc := A.isolated i k (by omega) (by omega)
  have many : T/4 < (Icc (5*T+T/4+1) (6*T)).card := by rw [Nat.card_Icc]; omega
  obtain ⟨s,hs,hgood⟩ := exists_mem_notMem_of_card_lt_card (exc.trans_lt many)
  obtain ⟨start,stop⟩ := mem_Icc.mp hs
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have good : ¬ Isolated (childScale G T (A.I (r+1))) i (2^k) (A.pick (r+1)) :=
    fun bad => hgood (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,bad⟩)
  have step := A.descent (r+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at step
  let P := childScale G T (A.I (r+1))
  let j := A.pick (r+1)
  have mem : j ∈ qualifying P i (2^k) := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change 2^k ≤ layerScale G T (i-1) ((A.I (r+1)).child (A.pick (r+1)).val) ∧
      2^k ≤ layerScale G T (i+1) ((A.I (r+1)).child (A.pick (r+1)).val)
    rw [← step]
    exact ⟨A.early_scale (by omega) (by omega : 5*T-1 ≤ 5*T) (by omega) (by omega)
      (le_min_iff.mp kmu).1, A.early_scale hi (by omega : 5*T-1 ≤ 5*T) (by omega)
      (by omega) (le_min_iff.mp kmu).2⟩
  have left : 2 ≤ ((qualifying P i (2^k)).filter (· < j)).card :=
    le_of_not_gt fun h => good ⟨mem,Or.inl h⟩
  have right : 2 ≤ ((qualifying P i (2^k)).filter (j < ·)).card :=
    le_of_not_gt fun h => good ⟨mem,Or.inr h⟩
  obtain ⟨a,ha⟩ := card_pos.mp ((by decide : 0 < 2).trans_le left)
  obtain ⟨b,hb⟩ := card_pos.mp ((by decide : 0 < 2).trans_le right)
  obtain ⟨ma,aj⟩ := mem_filter.mp ha
  obtain ⟨mb,jb⟩ := mem_filter.mp hb
  refine ⟨r, by omega, stop, A.early_scale (by omega) le_rfl (by omega) (by omega) ki,
    a,b,aj,jb,?_,(mem_filter.mp mb).2.2⟩
  have h := (mem_filter.mp ma).2.1
  unfold P childScale layerScale at h
  rw [Nat.sub_add_cancel lo] at h
  exact h

private theorem mid_width (hi : i < T^5) (hr : r+1 ≤ 6*T) (ht : 6*T ≤ t)
    (stop : t ≤ 10*T) :
    let I := A.I (r+1)
    G.mark (i+1) I.mid.right - G.mark (i+1) I.mid.left ≤ 2^(A.u i t) := by
  have row : i+1 < H := by have := A.rows; omega
  have lev := A.time_le_level hi stop
  have sub := A.nested (hr.trans (ht.trans lev)) (A.level_le hi stop)
  have lg := A.large
  have l : r+1 ≤ 12*T := by omega
  have length : 256 ≤ (A.I (r+1)).gaps := by
    rw [A.gaps _ l]
    exact levelGaps_lower (by omega) _
  have bound := (A.bounded l).2
  have ends := ColInterval.mid_inside length
  have mid : (A.I (r+1)).mid.left ≤ (A.I (r+1)).mid.right := by
    simp only [ColInterval.mid]
    unfold ColInterval.gaps at *
    omega
  have h := G.scale_bounds row (by omega : (A.I (r+1)).right < q)
    ends.1 mid ends.2 (repetitionCount_pos T) (enough_gaps A.large A.size (A.long l))
  rw [(A.u_spec hi stop).2.1]
  exact h.1.le.trans (G.reversibleScale_mono _ _ sub.1 sub.2)

/-- Pair the two types on opposite sides of the chosen child.
The child supplies the lower bound on the magnitude, and the
middle of the parent supplies the upper bound. -/
private theorem crossing (lo : 0 < i) (hi : i+1 < T^5)
    (hk : k ≤ min (A.u i (5*T)) (A.mu i (5*T))) (ht : 6*T ≤ t) (stop : t ≤ 10*T) :
    ∃ x y : Fin (2^(k-1)) ↪ ℕ, ∀ l,
      x l ∈ G.up (i+1) ∧ y l ∈ G.down (i+1) ∧
      G.mark (i+1) (A.I (12*T)).left ≤ G.pos (i+1) (x l) ∧
      G.pos (i+1) (y l) ≤ G.mark (i+1) (A.I (12*T)).right ∧
      G.pos (i+1) (x l) < A.oldLo i ∧ A.oldHi i < G.pos (i+1) (y l) ∧
      2^k ≤ 2 * (G.pos (i+1) (y l) - G.pos (i+1) (x l)) ∧
      G.pos (i+1) (y l) - G.pos (i+1) (x l) ≤ 2^(A.u i t) := by
  obtain ⟨r,early,late,scale,a,b,aj,jb,ha,hb⟩ := A.spanning_level lo hi hk
  have hh := A.rows
  have row : i+1 < H := by omega
  have big : 4 ≤ T := by have := A.large; omega
  have l : r+1 ≤ 12*T := by omega
  have top := (A.bounded l).2
  have bd : (A.I (r+1)).right < q := by omega
  have len := A.gaps (r+1) l
  have first := G.child_tokens big row (by omega : i < H) (Or.inl rfl) bd len a ha
  have last := G.child_tokens big row (by omega : i+2 < H) (Or.inr rfl) bd len b hb
  rw [dyadic_half, MarkedGrid.stock, if_pos (by omega : i < i+1)] at first
  rw [dyadic_half, MarkedGrid.stock, if_neg (by omega : ¬ i+2 < i+1)] at last
  obtain ⟨x,hx⟩ := first
  obtain ⟨y,hy⟩ := last
  have step := A.descent (r+1) (by omega) l
  rw [Nat.add_sub_cancel] at step
  have gap₁ := (A.I (r+1)).child_sep (Fin.lt_def.mp aj)
  have gap₂ := (A.I (r+1)).child_sep (Fin.lt_def.mp jb)
  rw [← step] at gap₁ gap₂
  have encl := A.nested (show 2*T ≤ r by omega) (by omega)
  have outer := A.nested l le_rfl
  have left := (ColInterval.child_enlarged big len a.isLt).1
  have right := (ColInterval.child_enlarged big len b.isLt).2
  have middle := ColInterval.mid_inside (show 256 ≤ (A.I (r+1)).gaps by
    rw [len]; exact levelGaps_lower big _)
  have old := A.long (show 2*T ≤ 12*T by omega)
  have power := Nat.pow_pos (n := 2) (Nat.pow_pos (n := T) (by decide : 0 < 2))
  have rightR := (A.bounded (show r ≤ 12*T by omega)).2
  have oldB := (A.bounded (show 2*T ≤ 12*T by omega)).2
  have len₁ := ColInterval.child_gaps len a.val
  have len₂ := ColInterval.child_gaps len b.val
  have size := levelGaps_lower big r
  unfold ColInterval.gaps at len₁ len₂
  have O₁ := G.mark_mono row (show (A.I (12*T)).left ≤ (A.I (r+1)).mid.left by omega)
    (by omega)
  have O₂ := G.mark_mono row (show (A.I (r+1)).mid.right ≤ (A.I (12*T)).right by omega)
    (by have := A.right; omega)
  have L := G.mark_mono row left (by omega)
  have R := G.mark_mono row right (by omega)
  have X := G.strict (i+1) (((A.I (r+1)).child a.val).right+1) (A.I r).left
    row (by omega) (by omega)
  have Y := G.strict (i+1) (A.I r).right (((A.I (r+1)).child b.val).left-1)
    row (by omega) (by omega)
  have X' := G.mark_mono row encl.1 (by omega)
  have Y' := G.mark_mono row encl.2 (by omega)
  have upper := A.mid_width (by omega : i < T^5) late ht stop
  have lower := scale.trans (G.reversibleScale_upper row (by omega) (repetitionCount_pos T) _)
  refine ⟨x,y,fun m => ?_⟩
  obtain ⟨mx,x1,x2⟩ := hx m
  obtain ⟨my,y1,y2⟩ := hy m
  have low := L.trans x1
  have high := y2.trans R
  have px := x2.trans_lt X
  have py := Y.trans_le y1
  exact ⟨mx,my,O₁.trans low,high.trans O₂,px.trans_le X',Y'.trans_lt py,
    lower.trans (Nat.mul_le_mul_left _ (tsub_le_tsub py.le px.le)),
    (tsub_le_tsub high low).trans upper⟩

/-- Equation (31), with the primary gain and count both given as
binary exponents. The same witnesses supply the enclosing swaps. -/
theorem enclosing_primary {P : ℕ} (lo : 0 < i) (hi : i+1 < T^5)
    (hk : P+5*T ≤ min (A.u i (5*T)) (A.mu i (5*T))) (ht : 6*T ≤ t) (stop : t ≤ 10*T) :
    ∃ e m : ℕ, T+P ≤ e ∧ e ≤ A.u i t ∧ T+P ≤ m ∧ m ≤ Nat.clog 2 n ∧
      G.Primary (i+1) (A.I (12*T)).left (A.I (12*T)).right (2^e) (2^m) ∧
      (A.stock i).Encloses m e (A.oldLo i) (A.oldHi i) := by
  obtain ⟨x,y,pairs⟩ := A.crossing lo hi hk ht stop
  let k := P+5*T
  have row : i+1 < H := by have := A.rows; omega
  have dyad : 0 < 2^k := Nat.pow_pos (by decide)
  let d (l : Fin (2^(k-1))) := G.pos (i+1) (y l) - G.pos (i+1) (x l)
  have info (l) : 0 < d l ∧ d l ≤ n ∧ d l ≤ 2^(A.u i t) := by
    obtain ⟨_,my,_,_,_,_,low,up⟩ := pairs l
    have b := G.pos_le _ _ row (mem_union_right _ my)
    refine ⟨?_,(Nat.sub_le _ _).trans b,up⟩
    unfold d
    unfold k at dyad
    omega
  obtain ⟨_,_,⟨e,_,rfl⟩,⟨m,rfl⟩,pos,bound,many,f,hf⟩ :=
    primary_bin d (Nat.pow_pos (by decide)) info ⟨_,rfl⟩
  have ht' := A.large
  have gain : T+P ≤ e := by
    let l : Fin (2^m) := ⟨0,pos⟩
    have low : 2^k ≤ 2 * d (f l) := (pairs (f l)).2.2.2.2.2.2.1
    have le : 2^k ≤ 2^(e+1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
      exact low.trans (Nat.mul_le_mul_left _ (hf l).2)
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
    unfold k at this
    omega
  have count : T+P ≤ m := by
    have log : Nat.clog 2 n ≤ T^3 := Nat.clog_le_of_le_pow
      (Nat.lt_pow_of_log_lt (by decide) A.size).le
    have loss : 2*(Nat.clog 2 n + 1) ≤ 2^T := by
      have := bins_mul_eight ht'
      omega
    have le : 2^(k-1) ≤ 2^(T+m) := by
      rw [Nat.pow_add]
      exact many.trans (Nat.mul_le_mul_right _ loss)
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
    unfold k at this
    omega
  refine ⟨e,m,gain,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound,count,?_,?_,?_⟩
  · have sub : (univ.image (f.trans x)) ⊆ G.up (i+1) ∪ G.down (i+1) := by
      intro v hv
      obtain ⟨l,_,rfl⟩ := mem_image.mp hv
      exact mem_union_left _ (pairs (f l)).1
    have hn := (card_le_card sub).trans (G.card_le _ row)
    rw [card_image_of_injective _ (f.trans x).injective, card_univ, Fintype.card_fin] at hn
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (hn.trans (Nat.le_pow_clog (by decide) _))
  · refine ⟨f.trans x,f.trans y,fun l => ?_⟩
    obtain ⟨mx,my,a,b,_⟩ := pairs (f l)
    exact ⟨mx,my,a,b,hf l⟩
  · refine ⟨f.trans x,f.trans y,(f.trans x).injective,(f.trans y).injective,fun l => ?_⟩
    obtain ⟨mx,my,a,b,old,old',_⟩ := pairs (f l)
    have width := (hf l).2
    have sep := (info (f l)).1
    unfold d at width sep
    have xy : G.pos (i+1) (x (f l)) ≤ G.pos (i+1) (y (f l)) := by omega
    exact ⟨mem_filter.mpr ⟨mx,row,a,xy.trans b⟩,mem_filter.mpr ⟨my,row,a.trans xy,b⟩,old,old',
      show G.pos (i+1) (y (f l)) ≤ G.pos (i+1) (x (f l)) + 2^e by omega⟩

end BDR.Sharp.HeightArray
