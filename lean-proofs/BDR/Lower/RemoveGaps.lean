import BDR.Lower.LineChanges

/-!
# Removing the horizontal gaps

Measure heights relative to the base of the extended core. A gap
column transferred in either direction decreases the coordinate sum
on A by at least H. The total possible gain from the two cores is
smaller than this loss, even allowing for the one-sided error E.
-/
namespace BDR.Lower
open Multiset

theorem Recount.remove_gaps {p q : Stock} {A B x y : Bag} {U H w z E : ℤ}
    (h : Recount (shiftStock w p + (0,A)) (shiftStock w q + (0,B)) x y z)
    (a : Bounded U p) (b : Bounded U q) (e : 0 ≤ E) (l : -E ≤ z)
    (r : E+2*U^2 < H) (high : ∀ v ∈ A, w+H ≤ v) (low : ∀ v ∈ B, v ≤ w-H) :
    ∃ i j, Recount p q i j z ∧ x = shift w i+A ∧ y = shift w j+B := by
  obtain ⟨s,t,c,d,f,g,xx,yy⟩ := h.share.split
  obtain ⟨i,j,k,rfl,rfl⟩ := f.unshift
  have m : c+d = A+B := by simpa only [full_pair,zero_add] using g.total
  obtain ⟨aa,ab,ba,bb,u,v,cc,dd⟩ := divide m
  have gain := (abs_le.mp (a.light.sums b.light k)).2
  have lose : num ba * (w+H) ≤ ba.sum := le_mass fun t ht =>
    high t (by rw [← u]; exact mem_add.mpr (.inr ht))
  have take : ab.sum ≤ num ab * (w-H) := mass_le fun t ht =>
    low t (by rw [← v]; exact mem_add.mpr (.inl ht))
  have n := h.count
  have s := h.sum
  simp only [xx,cc,full_add,full_shift,full_pair,zero_add,← u,num_add,num_shift,
    sum_add,mass_shift] at n s
  have zero : num ab + num ba = 0 := by
    by_contra hn
    have pos : 1 ≤ num ab + num ba := by have := num_nn ab; have := num_nn ba; omega
    have hp : 0 ≤ H := by linarith only [sq_nonneg U,r,e]
    have d₁ := congrArg (fun z : ℤ => z*w) n
    linarith only [d₁,gain,lose,take,s,l,r,le_mul_of_one_le_left hp pos]
  have za : ab = 0 := of_num_zero (by have := num_nn ab; have := num_nn ba; omega)
  have zb : ba = 0 := of_num_zero (by have := num_nn ab; have := num_nn ba; omega)
  simp only [za,zb,num_zero,add_zero,sum_zero] at n s
  rw [add_right_cancel n] at s
  refine ⟨i,j,⟨k,add_right_cancel n,by omega⟩,?_,?_⟩
  · rw [xx,cc,← u,za,zb]
  · rw [yy,dd,← v,za,zb]

namespace Plan
variable (p : Plan)

theorem guardedY {x : Bag} {q : Stock} (h : Tile x (full q) p.L p.L) :
    Bounded p.U (p.frame.stockY q) := by
  have t := p.frame.tile (x := x) (y := full q) h
  constructor
  · rw [Guard.full_stockY]
    exact fun z hz => ⟨(t.right _ hz).1,(t.right _ hz).2.trans
      (p.dims.2.1.trans p.dims.2.2)⟩
  · rw [Guard.full_stockY,t.cols]
    exact p.dims.2.2

theorem across_band {i : ℕ} {y z : ℤ} (h : z ∈ p.across i y) :
    z = y ∨ z = y+p.g := by
  rcases mem_add.mp h with v|v
  · exact Or.inl (mem_replicate.mp v).2
  · exact Or.inr (mem_replicate.mp v).2

theorem high_gap (i : ℕ) (z : ℤ) (h : z ∈ p.gapA i) : p.baseY i+p.half ≤ z := by
  rw [gapA] at h
  split at h
  · have e := p.across_band h
    rw [top,T] at e
    rw [baseY]
    have := p.gp
    omega
  · simp at h

theorem low_gap (i : ℕ) (z : ℤ) (h : z ∈ p.gapB i) : z ≤ p.baseY i-p.half := by
  rw [gapB] at h
  split at h
  · have e := p.across_band h
    rw [low] at e
    rw [baseY]
    have := p.gp
    omega
  · simp at h

theorem separated : p.E+2*p.U^2 < p.half := by
  rw [half]
  have v : 10 ≤ p.U := p.frame.enough
  nlinarith only [v,p.Ubig]

end Plan
end BDR.Lower
