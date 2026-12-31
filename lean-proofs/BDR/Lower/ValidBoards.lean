import BDR.Lower.PathTotals

/-! # The input requirements of the last reduction -/
namespace BDR.Lower.Plan
open Multiset
variable (p : Plan)

theorem boards_valid : p.boards.Valid := by
  have a := p.wholeA p.ref_size
  have b := p.wholeB p.ref_size
  refine ⟨⟨p.ra_pos,p.m_pos,p.rb_pos,p.width_pos⟩,p.pin_budget,?_,?_,?_,?_,p.balance_boards⟩
  · rw [p.row_pool,num_add,num_rev,num_rev]
    have u := a.row
    have v := b.row
    simp only [Groups.before,zero_add] at u v
    rw [u,v]
    rfl
  · rw [p.col_pool,num_add]
    have u := a.col
    have v := b.col
    simp only [Groups.before,zero_add] at u v
    change _ = p.m + (p.m-p.start)
    omega
  · intro x hx
    refine ⟨?_,p.row_units _ hx⟩
    change 0 ≤ x ∧ x ≤ p.m+(p.m-p.start)
    have := p.width_pos
    have := p.start_pos
    rw [p.row_pool,mem_add] at hx
    rcases hx with l|r
    · obtain ⟨z,hz,rfl⟩ := mem_map.mp l
      have e := a.row_range hz
      dsimp only at e
      omega
    · obtain ⟨z,hz,rfl⟩ := mem_map.mp r
      have e := b.row_range hz
      dsimp only at e
      omega
  · intro x hx
    refine ⟨?_,p.col_units _ hx⟩
    change 0 ≤ x ∧ x ≤ p.ra+p.rb
    have := p.ra_pos
    have := p.rb_pos
    rw [p.col_pool,mem_add] at hx
    rcases hx with l|r
    · have e := a.col_range l
      dsimp only at e
      omega
    · have e := b.col_range r
      dsimp only at e
      omega

end BDR.Lower.Plan
