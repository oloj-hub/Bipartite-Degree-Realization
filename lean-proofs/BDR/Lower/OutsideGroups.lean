import BDR.Lower.Windows

/-! # Fixing the two outside groups -/
namespace BDR.Lower.Plan
open Multiset
variable (p : Plan)

theorem S_huge : 1000000*p.W^2 ≤ p.S := by
  have e : p.W ≤ p.R := by have := p.Rbig; have := p.wp; omega
  have c := p.wp
  exact le_trans (by gcongr) p.Sbig

theorem K_huge (i : ℕ) : p.g < p.K i := by
  have v := p.coarse
  have w := p.S_huge.trans (p.Klarge i)
  nlinarith only [v.1,v.2.2.2.2.1,w]

theorem X_range (i : ℕ) (hi : i ≤ p.f) {x : ℤ} (hx : x ∈ p.A₀.X i+p.B₀.X i) :
    p.left i ≤ x ∧ x ≤ p.right i := by
  rcases mem_add.mp hx with e|e
  · have a := (p.atA p.ref_size hi).link.row_range e
    rw [posA,if_pos hi] at a
    exact a
  · cases i with
    | zero => simp [B₀,pathB] at e
    | succ i =>
      have a := (p.atB p.ref_size (show i < p.f from hi)).link.row_range e
      rw [posB,if_neg (Nat.succ_ne_zero _)] at a
      exact a

theorem Y_end {x : ℤ} (hx : x ∈ p.A₀.Y p.f+p.B₀.Y p.f) : p.rb+p.g < x := by
  simp [A₀,B₀,pathA,pathB,gapA,gapB] at hx
  have a := ((p.col_band (p.ref_size.A p.f le_rfl) p.f).2 x hx).1
  rw [baseY,p.last_gap] at a
  have := p.height
  have := p.sizes
  omega

namespace Validated
variable {p : Plan} {a b : Layout} (h : p.Validated a b p.g)
include h

theorem initial : a.X 0 = p.A₀.X 0 ∧ b.X 0 = 0 := by
  have e := h.sum_X (Nat.zero_le _)
  have c := (h.rowB (Nat.zero_le _)).add_row (u := b.X 0) le_rfl
  simp [slackAt,xAt,area_eq] at c
  have v : (b.X 0).sum ≤ num (b.X 0)*p.right 0 := mass_le fun x hx =>
    (p.X_range 0 (Nat.zero_le _) (by rw [← e]; exact mem_add.mpr (.inr hx))).2
  have z : b.X 0 = 0 := by
    apply of_num_zero
    by_contra hn
    have n : 1 ≤ num (b.X 0) := by have := num_nn (b.X 0); omega
    have s : p.start = p.right 0 + p.K 0 := p.left_next 0
    rw [s] at c
    have r := p.K_huge 0
    linarith only [v,c,r,le_mul_of_one_le_left ((show 0 ≤ p.g by have := p.gp; omega).trans r.le) n]
  simp only [z,B₀,pathB,lt_self_iff_false,if_false,add_zero] at e
  exact ⟨e,z⟩

theorem final_col : a.Y p.f = p.A₀.Y p.f ∧ b.Y p.f = 0 := by
  have e := h.sum_Y le_rfl
  have c := (h.colB le_rfl).take_col (u := b.Y p.f) le_rfl
  have y : yAt (b.before (p.f+1)) = p.rb := h.rowsB
  rw [slackAt,h.B.total,y] at c
  have v : num (b.Y p.f)*(p.rb+p.g+1) ≤ (b.Y p.f).sum := le_mass fun x hx => by
    have := p.Y_end (x := x) (by rw [← e]; exact mem_add.mpr (.inr hx))
    omega
  have z : b.Y p.f = 0 := by
    apply of_num_zero
    by_contra hn
    have n : 1 ≤ num (b.Y p.f) := by have := num_nn (b.Y p.f); omega
    have j : 0 ≤ p.g+1 := by have := p.gp; omega
    linarith only [v,c,le_mul_of_one_le_left j n]
  simp only [z,B₀,pathB,gapB,lt_self_iff_false,and_false,if_false,add_zero] at e
  exact ⟨e,z⟩

theorem final_probe : a.P p.f = 0 ∧ b.P p.f = 0 := by
  have e := h.sum_P le_rfl
  simpa [A₀,B₀,pathA,pathB] using e

theorem init_eq : a.turn 0 = p.A₀.turn 0 ∧ b.turn 0 = p.B₀.turn 0 := by
  simp only [Groups.turn_eq,Groups.before_zero,h.initial.1,h.initial.2]
  simp [B₀,pathB]

theorem init_account : p.Account (a.turn 0) (b.turn 0)
    (dy (a.turn 0) (p.A₀.turn 0)) (dx (a.turn 0) (p.A₀.turn 0)) := by
  have k := Nat.zero_le p.f
  refine ⟨(h.rowA k).last,(h.rowB k).last,?_⟩
  rw [h.init_eq.1,h.init_eq.2]
  simp only [slackAt,dy,dx,sub_self,p.b_defect k]
  linarith only [p.a_split k,(abs_le.mp (p.gainB_bound k)).2]

theorem final_turn : dx (a.turn p.f) (p.A₀.turn p.f) = 0 ∧
    dy (a.turn p.f) (p.A₀.turn p.f) = 0 := by
  have v := (p.wholeA p.ref_size).position
  have u : xAt 0 (a.before (p.f+1)) = p.m := by rw [xAt,zero_add]; exact h.colsA
  have w : yAt (a.before (p.f+1)) = p.ra := h.rowsA
  have r : xAt 0 (p.A₀.before (p.f+1)) = p.m := v.1
  rw [Groups.x_next,h.final_col.1] at u
  rw [Groups.x_next] at r
  rw [Groups.y_next,h.final_probe.1,num_zero] at w
  have t : yAt (p.A₀.turn p.f) = p.ra := (p.a_turn le_rfl).2
  rw [x_shift 0 (a.turn p.f) (p.A₀.turn p.f)] at u
  rw [y_shift (a.turn p.f) (p.A₀.turn p.f)] at w
  omega

end Validated
end BDR.Lower.Plan
