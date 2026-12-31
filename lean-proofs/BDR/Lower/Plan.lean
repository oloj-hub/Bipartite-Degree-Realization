import BDR.Lower.Dyadic

/-!
# Parameters for joining the cores

There are f+1 row groups and f+1 column groups. The two paths
use f+1 and f rectangles respectively. A new rectangle has width w
and height T. Its extended core starts halfway up the rectangle.
The two margins leave its columns far from the horizontal gaps.
-/
namespace BDR.Lower

structure Plan where
  f : ℕ
  d : ℕ
  g : ℤ
  L : ℤ
  P : ℤ
  Z : ℤ
  J : ℕ → Job
  chain : Chain f g L P J
  depth : f = 2^d
  room : (10*((f:ℤ)+1)*(P+10))^2 < g
  ratio : 100000000*((f:ℤ)+1)*(g+1) ≤ Z

namespace Plan
variable (p : Plan)

def F := (p.f:ℤ)+1
def budget := p.F*p.L^2
def E := 100*p.budget

theorem many : 4 ≤ p.f := p.chain.many
theorem Fbig : 5 ≤ p.F := by have := p.many; unfold F; omega
theorem Fpos : 0 ≤ p.F := by have := p.Fbig; omega
theorem gp : 1 ≤ p.g := p.chain.positive
theorem lp : 1 ≤ p.L := p.chain.size
theorem enough : p.g ≤ p.L := p.chain.small
theorem units : p.g ∣ p.L := p.chain.unit
theorem base : p.F ≤ p.budget ∧ p.L ≤ p.budget := by
  have a := p.Fbig
  have b := p.lp
  exact ⟨le_mul_of_one_le_right p.Fpos (one_le_pow₀ b), (show p.L ≤ p.L^2 by nlinarith).trans
    (le_mul_of_one_le_left (sq_nonneg _) (by omega))⟩
theorem Ebig : 10 ≤ p.E := by have := p.base; have := p.Fbig; unfold E; omega
theorem Eunit : p.g ∣ p.E := dvd_mul_of_dvd_right
  (dvd_mul_of_dvd_right (dvd_pow p.units (by decide : 2 ≠ 0)) _) _

def frame : Guard := ⟨p.L,⟨p.E,p.Ebig⟩,le_trans (by decide) p.lp,
  by change p.L ≤ p.E; have := p.base; have := p.lp; unfold E; omega⟩

def w := p.frame.W
def h := p.frame.H
def U := p.frame.U
def half := 1000*p.U^2
def T := 2*p.half
def W := 100*p.T
def rest := p.half - p.h

theorem dims : p.L ≤ p.h ∧ p.h ≤ p.w ∧ p.w ≤ p.U := p.frame.dims
theorem Ubig : p.E ≤ p.U :=
  p.frame.grows.trans (le_add_of_nonneg_right p.frame.high.nonneg)
theorem height : 1000*p.U ≤ p.half := by
  have u := p.Ubig
  have b := p.Ebig
  unfold half
  nlinarith
theorem space : 0 ≤ p.rest ∧ p.half + p.h + p.rest = p.T := by
  have := p.dims
  have := p.height
  have := p.lp
  unfold rest T
  omega
theorem sizes : 100 ≤ p.W ∧ 100*p.g ≤ p.T ∧ 100*p.w ≤ p.T ∧
    p.F ≤ p.U ∧ p.E ≤ p.U ∧ 10 ≤ p.U ∧ p.U ≤ p.T := by
  have := p.dims
  have := p.enough
  have := p.gp
  have := p.height
  have := p.Ubig
  have := p.Ebig
  have l := p.base
  have e : p.F ≤ p.E := by unfold E; have := p.Fbig; omega
  unfold W T
  omega

theorem coarse : 100 ≤ p.W ∧ 0 < p.w ∧ p.w ≤ p.W ∧ p.T+p.g ≤ p.W ∧
    p.g ≤ p.W ∧ p.E ≤ p.W ∧ p.F ≤ p.W := by
  have := p.sizes
  have := p.dims
  have := p.lp
  have := p.gp
  unfold W at *
  omega

theorem wUnit : p.g ∣ p.w := (p.frame.units p.units p.Eunit).1
theorem hUnit : p.g ∣ p.h := (p.frame.units p.units p.Eunit).2.1
theorem Uunit : p.g ∣ p.U := (p.frame.units p.units p.Eunit).2.2
theorem halfUnit : p.g ∣ p.half := dvd_mul_of_dvd_right
  (dvd_pow p.Uunit (by decide : 2 ≠ 0)) _
theorem Tunit : p.g ∣ p.T := dvd_mul_of_dvd_right p.halfUnit _
theorem Wunit : p.g ∣ p.W := dvd_mul_of_dvd_right p.Tunit _

theorem Zbig : 100000000*p.F ≤ p.Z ∧ 100000000*p.g ≤ p.Z := by
  have a := p.gp
  have b := p.Fbig
  have h : 100000000*p.F*(p.g+1) ≤ p.Z := p.ratio
  constructor <;> linarith only [h,b,a,mul_le_mul_of_nonneg_right b (show 0 ≤ p.g by omega)]

theorem Zpos : 100000000 ≤ p.Z := by have := p.Zbig; have := p.Fbig; omega

end Plan
end BDR.Lower
