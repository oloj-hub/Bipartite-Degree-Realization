import BDR.Lower.Stocks

/-!
# A wide strip with one pinned row

A strip has q rows. With S=q², its width is 8qS. All rows except
the pin lie S below the midpoint. The pin makes up the difference.
This keeps all coordinates in the middle third and introduces a
unit difference in the divisibility test for the row counts.
-/
namespace BDR.Lower
open Multiset

structure Strip where
  U : ℤ
  enough : 10 ≤ U

namespace Strip
variable (s : Strip)

def half := 1000*s.U^4
def q := 2*s.half
def S := s.q^2
def width := 8*s.q*s.S
def regular := (4*s.q-1)*s.S
def pin := (5*s.q-1)*s.S
def row := fixedOne s.pin + loose (s.q-1) s.regular
def col := loose s.width s.half

theorem u : 0 ≤ s.U := by have := s.enough; omega
theorem growth : 1000*s.U^3 ≤ s.half :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by have := s.enough; omega)
    (by decide : 3 ≤ 4)) (by decide)
theorem cube : s.U^2 ≤ s.U^3 :=
  pow_le_pow_right₀ (by have := s.enough; omega) (by decide)
theorem sq : s.U ≤ s.U^2 := by nlinarith only [s.enough]
theorem q_big : 1000*s.U^3 ≤ s.q := by
  rw [q]; have := s.growth; have := s.sq; have := s.cube; have := s.u; omega
theorem big : 1000*s.U ≤ s.q := by have := s.q_big; have := s.sq; have := s.cube; omega
theorem many : 100 ≤ s.q := by have := s.big; have := s.enough; omega
theorem pos : 0 ≤ s.q := by have := s.many; omega
theorem spare : 0 ≤ s.q-1 := by have := s.many; omega
theorem Sbig : s.q ≤ s.S := by rw [S]; nlinarith only [s.many]
theorem Spos : 0 < s.S := by have := s.Sbig; have := s.many; omega
theorem wide : s.q ≤ s.width := by
  rw [width]
  exact (show s.q ≤ 8*s.q by have := s.pos; omega).trans
    (le_mul_of_one_le_right (by have := s.pos; omega) (by have := s.Spos; omega))
theorem nonneg : 0 ≤ s.width := s.pos.trans s.wide

theorem midX : Middle (full s.row) s.width := by
  have a : 100*s.S ≤ s.q*s.S := mul_le_mul_of_nonneg_right s.many s.Spos.le
  rw [row,full_add,full_loose,full_fixedOne]
  refine (Middle.single ?_).add (Middle.rep ?_)
  all_goals
    simp only [Mid,width,pin,regular]
    constructor <;> linarith only [a,s.Spos]

theorem midY : Middle (full s.col) s.q := by
  rw [col,full_loose]
  apply Middle.rep
  have := s.pos
  unfold Mid
  rw [q] at *
  omega

@[simp] theorem nr : num (full s.row) = s.q := by
  rw [row,full_add,full_fixedOne,full_loose,num_add,num_one,num_copies s.spare]; omega
@[simp] theorem nc : num (full s.col) = s.width := num_copies s.nonneg _

theorem tile : Tile (full s.row) (full s.col) s.width s.q :=
  ⟨s.nr,s.nc,s.midX.inside,s.midY.inside⟩

theorem zero : defect (full s.row) (full s.col) = 0 := by
  rw [defect,s.nr,s.nc,row,col,full_add,full_fixedOne,full_loose,full_loose,
    sum_add,sum_singleton,mass_copies s.spare,mass_copies s.nonneg,pin,regular,width,q]
  ring

theorem pass {a : ℤ} (h : 0 ≤ a) : Pass (full s.row) (full s.col) a a :=
  Middle.pass (by rw [s.nc]; exact s.midX) (by rw [s.nr]; exact s.midY)
    h h (by rw [s.zero,add_zero])

theorem flip : Tile (rev s.width (full s.row)) (rev s.q (full s.col)) s.width s.q :=
  ⟨by simp,by simp,s.midX.reflected.inside,s.midY.reflected.inside⟩

theorem reflected_zero : defect (rev s.width (full s.row)) (rev s.q (full s.col)) = 0 := by
  have z := s.zero
  simp only [defect,num_rev,mass_rev,nr,nc] at z ⊢
  linarith only [z]

theorem reflected_pass {a : ℤ} (h : 0 ≤ a) :
    Pass (rev s.width (full s.row)) (rev s.q (full s.col)) a a :=
  Middle.pass (by rw [s.flip.cols]; exact s.midX.reflected)
    (by rw [s.flip.rows]; exact s.midY.reflected) h h (by rw [s.reflected_zero,add_zero])

variable {g : ℤ}
theorem unit_half (h : g ∣ s.U) : g ∣ s.half :=
  dvd_mul_of_dvd_right (dvd_pow h (by decide : 4 ≠ 0)) _
theorem unit_q (h : g ∣ s.U) : g ∣ s.q := dvd_mul_of_dvd_right (s.unit_half h) _
theorem unit_S (h : g ∣ s.U) : g ∣ s.S := dvd_pow (s.unit_q h) (by decide : 2 ≠ 0)
theorem unit_width (h : g ∣ s.U) : g ∣ s.width := dvd_mul_of_dvd_right (s.unit_S h) _
theorem unit_row (h : g ∣ s.U) : UnitBag g (full s.row) := by
  rw [row,full_add,full_fixedOne,full_loose]
  exact (UnitBag.single (dvd_mul_of_dvd_right (s.unit_S h) _)).add
    (UnitBag.repeated _ (dvd_mul_of_dvd_right (s.unit_S h) _))
theorem unit_col (h : g ∣ s.U) : UnitBag g (full s.col) := UnitBag.repeated _ (s.unit_half h)

end Strip
end BDR.Lower
