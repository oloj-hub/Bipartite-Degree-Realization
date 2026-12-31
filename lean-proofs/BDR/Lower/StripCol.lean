import BDR.Lower.StripRow

/-! # Bounding and then fixing the uniform columns of a strip -/
namespace BDR.Lower.Strip
open Multiset
variable (s : Strip) {p q : Stock} {x y : Bag} {d z : ℤ}

theorem col_partition (h : Recount (s.cols d p) (s.cols d q) x y z) :
    ∃ u v r t, Share p q u v ∧ 0 ≤ r ∧ 0 ≤ t ∧ r+t = s.width+s.width ∧
      x = u + copies r (d+s.half) ∧ y = v + copies t (d+s.half) ∧
      r-s.width = -(num u - num (full p)) ∧
      (d+s.half)*(r-s.width) + (u.sum - (full p).sum) = z := by
  obtain ⟨u,v,l,m,g,k,rfl,rfl⟩ := h.share.split
  obtain ⟨a,b,e,rfl,rfl⟩ := k.unshift
  obtain ⟨r,t,hr,ht,w,rfl,rfl⟩ := e.free s.nonneg s.nonneg
  have c := h.count
  have j := h.sum
  simp only [full_cols,moreY,col,full_loose,shift_copies,sum_add,mass_copies hr,
    mass_copies s.nonneg,num_add,num_copies hr,num_copies s.nonneg] at j c
  exact ⟨u,v,r,t,g,hr,ht,w,by rw [shift_copies],by rw [shift_copies],
    by omega,by linarith only [j]⟩

theorem column_limit (hd : 0 ≤ d ∧ d ≤ s.U) (a : Bounded s.U p) (b : Bounded s.U q)
    (h : Recount (s.cols d p) (s.cols d q) x y z) : |z| ≤ 4*s.U*s.q := by
  obtain ⟨u,v,r,t,g,_,_,_,_,_,c,j⟩ := s.col_partition h
  have p := s.big
  have t := s.u
  have l := a.light.sums b.light g
  have m : |(d+s.half)*(r-s.width)| ≤ s.q*s.U := by
    rw [abs_mul,c,abs_neg]
    apply mul_le_mul _ (a.counts b g) (abs_nonneg _) s.pos
    have n := s.pos
    rw [Strip.q] at p n ⊢
    rw [abs_le]
    omega
  rw [← j]
  apply (abs_add_le _ _).trans
  linarith only [l,m,mul_le_mul_of_nonneg_right p t,sq_nonneg s.U]

theorem restore_cols (hd : 0 ≤ d) (a : Bounded s.U p) (b : Bounded s.U q)
    (h : Recount (s.cols d p) (s.cols d q) x y z) (small : |z| ≤ 10*s.U^3) :
    ∃ u v, Recount p q u v z ∧ x = s.moreY d u ∧ y = s.moreY d v := by
  obtain ⟨u,v,r,t,g,_,_,w,e,f,c,j⟩ := s.col_partition h
  have m := s.col_test hd (z := r-s.width) (a.light.sums b.light g)
    (by rw [j]; exact small)
  rw [m,mul_zero,zero_add] at j
  refine ⟨u,v,⟨g,by omega,j⟩,?_,?_⟩
  · rw [e,moreY,col,full_loose,shift_copies,show r = s.width by omega]
  · rw [f,moreY,col,full_loose,shift_copies,show t = s.width by omega]

end BDR.Lower.Strip
