import BDR.Lower.Recount

/-! # Recovering the selections below a strip -/
namespace BDR.Lower.Strip
open Multiset
variable (s : Strip)

def rows (d m : ℤ) (p : Stock) :=
  p + shiftStock d s.row + loose m (d+s.width)
def cols (d : ℤ) (p : Stock) := p + shiftStock d s.col
def moreX (d m : ℤ) (x : Bag) :=
  x + shift d (full s.row) + copies m (d+s.width)
def moreY (d : ℤ) (y : Bag) := y + shift d (full s.col)

theorem full_rows (d m : ℤ) (p : Stock) :
    full (s.rows d m p) = s.moreX d m (full p) := by simp [rows,moreX]
theorem full_cols (d : ℤ) (p : Stock) :
    full (s.cols d p) = s.moreY d (full p) := by simp [cols,moreY]

theorem row_partition {d : ℤ} {x y : Bag}
    (h : Share (shiftStock d s.row) (shiftStock d s.row) x y) :
    ∃ i j, 0 ≤ i ∧ 0 ≤ j ∧ i+j = s.q-1 + (s.q-1) ∧
      x = {d+s.pin} + copies i (d+s.regular) ∧ y = {d+s.pin} + copies j (d+s.regular) := by
  obtain ⟨a,b,c,rfl,rfl⟩ := h.unshift
  obtain ⟨u,v,l,r,t,m,rfl,rfl⟩ := c.split
  obtain ⟨i,j,hi,hj,e,rfl,rfl⟩ := m.free s.spare s.spare
  exact ⟨i,j,hi,hj,e,by simp only [t.fixed.1,shift_add,shift_copies,shift_one],
    by simp only [t.fixed.2,shift_add,shift_copies,shift_one]⟩

variable {p q : Stock} {x y : Bag} {d n m z : ℤ}

theorem restore_rows (hd : 0 ≤ d ∧ d ≤ s.U)
    (hn : 0 ≤ n) (hm : 0 ≤ m) (a : Light s.U p) (b : Light s.U q)
    (h : Recount (s.rows d n p) (s.rows d m q) x y z)
    (small : |z| ≤ 10*s.U^2*s.q) :
    |z| ≤ 2*s.U^2 ∧ ∃ u v, Recount p q u v z ∧
      x = s.moreX d n u ∧ y = s.moreX d m v := by
  obtain ⟨l,r,u,v,g₀,k₀,rfl,rfl⟩ := h.share.split
  obtain ⟨R,S,hR,hS,e,rfl,rfl⟩ := k₀.free hn hm
  obtain ⟨x,y,A,B,g,k,rfl,rfl⟩ := g₀.split
  obtain ⟨i,j,hi,hj,f,rfl,rfl⟩ := s.row_partition k
  have m₀ := a.sums b g
  have u₀ := h.sum
  have c := h.count
  simp only [full_rows,moreX,row,full_add,full_fixedOne,full_loose,shift_add,shift_one,
    shift_copies,sum_add,sum_singleton,mass_copies hi,mass_copies hR,mass_copies hn,
    mass_copies s.spare,num_add,num_one,num_copies hi,num_copies hR,num_copies hn,
    num_copies s.spare] at u₀ c ⊢
  have w : (d+s.width)*(R-n) + (d+s.regular)*(i-(s.q-1)) + (x.sum - (full p).sum) = z := by
    linarith only [u₀]
  have := s.many
  obtain ⟨r₁,r₂⟩ := s.row_test hd (r := R-n) (z := i-(s.q-1))
    (by rw [abs_le]; omega) m₀ (by rw [w]; exact small)
  have V : R = n := by omega
  have W : S = m := by omega
  have I : i = s.q-1 := by omega
  have J : j = s.q-1 := by omega
  rw [r₁,r₂,mul_zero,mul_zero,zero_add,zero_add] at w
  exact ⟨w ▸ m₀,x,y,⟨g,by omega,w⟩,by rw [V,I],by rw [W,J]⟩

end BDR.Lower.Strip
