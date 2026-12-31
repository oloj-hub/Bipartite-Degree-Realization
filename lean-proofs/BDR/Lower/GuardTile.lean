import BDR.Lower.Guards

/-! # Adding and removing the strips preserves the cut conditions -/
namespace BDR.Lower.Guard
open Multiset
variable (G : Guard) {x y : Bag} {a b n m : ℤ}

theorem front (h : Tile x y G.L G.L) : Tile (G.frontX x) (G.frontY y) G.w G.h :=
  G.low.flip.join h

theorem tile (h : Tile x y G.L G.L) : Tile (G.extendX x) (G.extendY y) G.W G.H :=
  (G.front h).join G.high.tile

theorem defect_eq (h : Tile x y G.L G.L) : defect (G.extendX x) (G.extendY y) = defect x y := by
  rw [extendX,extendY,(G.front h).defect_add,G.high.zero,add_zero,frontX,frontY,
    G.low.flip.defect_add,G.low.reflected_zero,zero_add]

theorem pass_iff (h : Tile x y G.L G.L) :
    Pass (G.extendX x) (G.extendY y) a b ↔ Pass x y a b := by
  constructor
  · intro e
    have u : b = a + defect (G.frontX x) (G.frontY y) := by
      rw [e.ends,extendX,extendY,(G.front h).defect_add,G.high.zero,add_zero]
    have f := ((G.front h).separate e u).1
    exact (G.low.flip.separate f (by rw [G.low.reflected_zero,add_zero])).2
  · intro e
    exact (G.front h).glue G.high.tile
      (G.low.flip.glue h (G.low.reflected_pass e.first) e) (G.high.pass e.last)

theorem stockX_share {p q : Stock} (h : Share p q x y) (a b c d : ℤ) :
    Share (G.stockX a b p) (G.stockX c d q) (G.withEnds a b x) (G.withEnds c d y) := by
  have t : Share (G.leadX a p) (G.leadX c q)
      (copies a 0 + G.frontX x) (copies c 0 + G.frontX y) := by
    have e := (Share.refl (loose a 0) (loose c 0)).add
      ((Share.refl (reflect G.low.width G.low.row) (reflect G.low.width G.low.row)).add
        (h.shifted G.low.width))
    simpa only [leadX,frontX,full_loose,full_reflect] using e
  have e := (t.add (Share.refl (shiftStock G.w G.high.row) (shiftStock G.w G.high.row))).add
    (Share.refl (loose b G.W) (loose d G.W))
  simpa only [stockX,Strip.rows,withEnds,extendX,full_shift,full_loose,W,add_assoc] using e

theorem stockY_share {p q : Stock} (h : Share p q x y) :
    Share (G.stockY p) (G.stockY q) (G.extendY x) (G.extendY y) := by
  have e := ((Share.refl (reflect G.low.q G.low.col) (reflect G.low.q G.low.col)).add
    (h.shifted G.low.q)).add
      (Share.refl (shiftStock G.h G.high.col) (shiftStock G.h G.high.col))
  simpa only [stockY,Strip.cols,leadY,extendY,frontY,full_shift,full_reflect] using e

theorem front_row_light {p : Stock} (h : Bounded G.L p) (n : ℤ) :
    Light G.high.U (G.leadX n p) := by
  apply Light.extra
  apply Bounded.light
  have a := G.dim
  constructor
  · rw [full_add,full_reflect,full_shift]
    intro z hz
    have f := G.low.flip.left.join h.range G.low.nonneg G.size z hz
    exact ⟨f.1,f.2.trans a.2.2⟩
  · rw [full_add,full_reflect,full_shift,num_add,num_rev,num_shift,G.low.nr]
    have := h.size
    unfold Guard.h at a
    omega

theorem front_col_bound {p : Stock} (h : Bounded G.L p) :
    Bounded G.high.U (G.leadY p) := by
  have a := G.dim
  constructor
  · rw [full_leadY]
    intro z hz
    have f := G.low.flip.right.join h.range G.low.pos G.size z hz
    exact ⟨f.1,f.2.trans (a.2.1.trans a.2.2)⟩
  · rw [full_leadY,frontY,num_add,num_rev,num_shift,G.low.nc]
    have := h.size
    unfold Guard.w at a
    omega

theorem units {g : ℤ} (d : g ∣ G.L) (e : g ∣ G.low.U) :
    g ∣ G.W ∧ g ∣ G.H ∧ g ∣ G.U := by
  have u : g ∣ G.high.U := dvd_add e (G.low.unit_width e)
  exact ⟨dvd_add (dvd_add (G.low.unit_width e) d) (G.high.unit_width u),
    dvd_add (dvd_add (G.low.unit_q e) d) (G.high.unit_q u),dvd_add u (G.high.unit_width u)⟩

theorem unitX {g : ℤ} (d : g ∣ G.L) (e : g ∣ G.low.U) (a : UnitBag g x) :
    UnitBag g (G.extendX x) := by
  have u : g ∣ G.high.U := dvd_add e (G.low.unit_width e)
  have r := G.low.unit_width e
  exact (((G.low.unit_row e).reflected r).add (a.shifted r)).add
    ((G.high.unit_row u).shifted (dvd_add r d))

theorem unitY {g : ℤ} (d : g ∣ G.L) (e : g ∣ G.low.U) (a : UnitBag g y) :
    UnitBag g (G.extendY y) := by
  have u : g ∣ G.high.U := dvd_add e (G.low.unit_width e)
  have r := G.low.unit_q e
  exact (((G.low.unit_col e).reflected r).add (a.shifted r)).add
    ((G.high.unit_col u).shifted (dvd_add r d))

theorem pinsX (p : Stock) (n m : ℤ) : num (G.stockX n m p).1 = num p.1+2 := by
  simp only [stockX,Strip.rows,leadX,reflect,shiftStock,Strip.row,loose,fixedOne,
    Prod.fst_add,num_rev,num_shift,num_add,num_zero,num_one]
  omega

theorem pinsY (p : Stock) : num (G.stockY p).1 = num p.1 := by
  simp only [stockY,Strip.cols,leadY,reflect,shiftStock,Strip.col,loose,
    Prod.fst_add,num_rev,num_shift,num_add,num_zero,add_zero,zero_add]

end BDR.Lower.Guard
