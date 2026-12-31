import BDR.Lower.GroupSizes

/-! # Consequences of the supply bounds for one path -/
namespace BDR.Lower.Plan
open Multiset
variable (p : Plan)

theorem referenceA : p.Included p.A₀ := by
  refine ⟨fun _ _ => le_add_right _ _,fun _ _ => le_add_right _ _,
    fun _ _ => le_add_right _ _,?_⟩
  intro i _ hi
  simp only [A₀,pathA,if_pos hi,p.probes_num]
  exact p.gp

namespace Included
variable {p : Plan} {z : Layout} (e : p.Included z) {i : ℕ}
include e

theorem rows (hi : i ≤ p.f) : num (z.X i) ≤ 2*(p.T+p.V i) :=
  (num_le (e.X i hi)).trans (p.x_pair hi)

theorem cols (hi : i < p.f) : num (z.Y i) ≤ 2*(p.w+p.K i) :=
  (num_le (e.Y i hi)).trans (p.y_pair hi)

theorem probe_copies (hi : i < p.f) :
    num (z.P i) ≤ 2*p.g ∧ z.P i = copies (num (z.P i)) (p.probe i) := by
  obtain ⟨n,hn,hn',eq⟩ := p.probe_pair hi
  obtain ⟨j,u,v,k⟩ := fromCopies hn ((e.P i hi).trans_eq eq)
  rw [k,num_copies u]
  exact ⟨v.trans hn',rfl⟩

theorem probes (hi : i < p.f) : num (z.P i) ≤ 2*p.g := (e.probe_copies hi).1

theorem row_range (hi : i ≤ p.f) {x : ℤ} (h : x ∈ z.X i) :
    p.left i ≤ x ∧ x ≤ p.right i :=
  p.X_range i hi (mem_of_le (e.X i hi) h)

theorem probe_coord (hi : i < p.f) {x : ℤ} (h : x ∈ z.P i) :
    x = p.probe i := by
  rw [(e.probe_copies hi).2] at h
  exact (mem_replicate.mp h).2

theorem col_range (hi : i < p.f) {x : ℤ} (h : x ∈ z.Y i) :
    p.low i ≤ x ∧ x ≤ p.top i+p.g :=
  p.y_range hi (mem_of_le (e.Y i hi) h)

end Included

theorem V_scale {i : ℕ} (hp : 0 < i) (hi : i < p.f) :
    100000000*p.F*p.W ≤ p.V i := by
  have w := p.wp
  have c := p.cw
  have := p.Fpos
  exact le_trans (mul_le_mul_of_nonneg_left
    (show p.W ≤ (p.C*p.W)^2 by nlinarith only [c,w]) (by positivity)) (p.Vlarge hp hi)

theorem V_vertical {i : ℕ} (hp : 0 < i) (hi : i < p.f) :
    1000000*(p.C*p.W)^2 ≤ p.V i := by
  have := p.Fbig
  exact le_trans (mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)) (p.Vlarge hp hi)

theorem count_limit {i j : ℕ} (hj : j ≤ p.f) : ((j-i : ℕ) : ℤ) ≤ p.F := by
  unfold F
  omega

theorem shrink {c n m : ℤ} (hc : c ≤ p.F) (hm : 0 ≤ m)
    (h : 1000000*p.F*n ≤ c*m) : 1000000*n ≤ m := by
  have f := p.Fbig
  apply le_of_mul_le_mul_left _ (show 0 < p.F by omega)
  linarith only [h,mul_le_mul_of_nonneg_right hc hm]

end BDR.Lower.Plan
