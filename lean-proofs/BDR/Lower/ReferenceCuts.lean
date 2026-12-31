import BDR.Lower.Positions

/-!
# The cost of a split rectangle

At a turn, A has counted the rows of a rectangle without its
columns. We can complete the rectangle to get the next known
defect. At a before cut on B we can take the columns away instead.
The height range of the omitted or extra columns costs at most T*w.
-/
namespace BDR.Lower.Plan
open Multiset
variable (p : Plan) {i : ℕ}

theorem col_band {x y : Bag} (h : Tile x y p.L p.L) (j : ℕ) :
    num (p.colBlock j y) = p.w ∧
    ∀ t ∈ p.colBlock j y, p.baseY j ≤ t ∧ t ≤ p.baseY j+p.h := by
  have e := (p.rectangle h j j).link
  have a : p.left j + num (p.colBlock j y) = p.left j + p.w := e.col
  exact ⟨add_left_cancel a,fun _ ht => e.col_range ht⟩

theorem col_level {x y : Bag} (h : Tile x y p.L p.L) (j : ℕ) :
    ∀ t ∈ p.colBlock j y, p.bottom j ≤ t ∧ t ≤ p.top j := by
  intro t ht
  have a := (p.col_band h j).2 t ht
  have := p.space
  have := p.height
  have := p.sizes
  rw [baseY] at a
  rw [top]
  omega

theorem a_defect (hi : i ≤ p.f+1) :
    area 0 (p.A₀.before i) = p.gainA p.reference i :=
  (p.a_link hi).position.2.2

theorem b_defect (hi : i ≤ p.f) :
    area p.start (p.B₀.turn i) = p.gainB p.reference i :=
  (p.b_link hi).position.2.2

theorem a_split (hi : i ≤ p.f) :
    area 0 (p.A₀.turn i) ≤ p.budget + p.T*p.w := by
  have e := ((p.a_link (Nat.le_succ_of_le hi)).join (p.atA p.ref_size hi).link).position.2.2
  let c := p.colBlock i (p.reference.ay i)
  have eq : area 0 (p.A₀.turn i + (0,c)) = p.gainA p.reference (i+1) := by
    rw [Groups.turn_eq, add_assoc]
    simp only [Prod.mk_add_mk,add_zero,zero_add]
    rw [gainA, gain_step]
    exact e
  have t := p.ref_size.A i hi
  have m : num c * p.bottom i ≤ c.sum :=
    le_mass (fun s hs => (p.col_level t i s hs).1)
  have n : num c = p.w := (p.col_band t i).1
  rw [area_col, (p.a_turn hi).2, top, n] at eq
  rw [n] at m
  linarith only [eq,m,(abs_le.mp (p.gainA_bound (i := i+1) (Nat.succ_le_succ hi))).2]

theorem b_split (hi : i < p.f) :
    area p.start (p.B₀.before (i+1)) ≤ p.budget + p.T*p.w := by
  let s := p.B₀.turn i + (p.B₀.P i,p.gapB i)
  let c := p.colBlock i (p.reference.byCol i)
  have e := ((p.b_link hi.le).join (p.gap_b (v := p.reference) hi).link).position
  have y : yAt s = p.bottom i := e.2.1
  have d : area p.start s = p.gainB p.reference i + 0 := e.2.2
  have eq : p.B₀.before (i+1) = s+(0,c) := by
    rw [Groups.next]
    simp only [s,c,add_assoc,Prod.mk_add_mk,add_zero,B₀,pathB,if_pos hi]
    rw [add_comm (p.colBlock _ _)]
  have t := p.ref_size.B i hi
  have m : c.sum ≤ num c * p.top i :=
    mass_le (fun z hz => (p.col_level t i z hz).2)
  have n : num c = p.w := (p.col_band t i).1
  rw [eq, area_col, d, y, n]
  rw [n,top] at m
  linarith only [m,(abs_le.mp (p.gainB_bound hi.le)).2]

theorem wide : p.E ≤ p.w := by
  have a : p.E ≤ p.frame.high.U := p.frame.grows
  have b := p.frame.high.big
  have c := p.frame.high.wide
  have := p.Ebig
  have := p.frame.dim
  change p.E ≤ p.frame.w + p.frame.high.width
  omega

theorem tolerance : 2*p.g + 2*p.budget < p.g*p.w := by
  have a := le_mul_of_one_le_left p.coarse.2.1.le p.gp
  have b := p.wide
  rw [E] at b
  have := p.enough
  have := p.base
  have := p.gp
  omega

end BDR.Lower.Plan
