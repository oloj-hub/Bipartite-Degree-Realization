import BDR.Lower.PlanTree

/-!
# Choosing the lengths of the gaps

Use a single ratio Z. The largest vertical gap in each interval is
at its middle. On the horizontal axis lengths decrease with depth
while the offsets of the probes increase. The factor C bounds the
ratio between any two horizontal lengths. R dominates the total
number of rows and S is the common unit of the horizontal gaps.
-/
namespace BDR.Lower.Plan
variable (p : Plan)

def C := p.Z^p.d
def baseM := 100000000*(p.C*p.W)^3
def M (i : ℕ) := p.baseM * p.Z^rank p.d i
def V (i : ℕ) := if i = 0 ∨ p.f ≤ i then 0 else p.M i
def R := 1000000*p.F*(p.baseM*p.C+p.W)
def S := 1000000*p.R^6
def K (i : ℕ) := p.S*(p.C*p.Z)*p.Z^endRank p.d i
def lag (i : ℕ) := p.S*p.Z^(p.d-endRank p.d i)

theorem Zone : 1 ≤ p.Z := by have := p.Zpos; omega
theorem zp : 0 < p.Z := p.Zone
theorem zpow (m : ℕ) : 1 ≤ p.Z^m := one_le_pow₀ p.Zone
theorem cp : 1 ≤ p.C := p.zpow _
theorem wp : 100 ≤ p.W := p.coarse.1
theorem cw : p.W ≤ p.C*p.W :=
  le_mul_of_one_le_left (by have := p.wp; omega) p.cp

theorem Mlarge : 100000000*p.F*(p.C*p.W)^2 ≤ p.baseM := by
  have a := p.coarse
  unfold baseM
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left (a.2.2.2.2.2.2.trans p.cw) (sq_nonneg (p.C*p.W))]

theorem Mbig : 100000000*p.W^2 ≤ p.baseM := by
  apply le_trans _ p.Mlarge
  have h := p.cw
  have e := p.Fbig
  have w := p.wp
  exact mul_le_mul (by omega) (pow_le_pow_left₀ (by omega) h _) (sq_nonneg _) (by omega)

theorem Mp : 0 < p.baseM := by have := p.wp; nlinarith only [p.Mbig,this]

theorem Mbound (i : ℕ) : p.baseM ≤ p.M i ∧ p.M i ≤ p.baseM*p.C :=
  ⟨le_mul_of_one_le_right p.Mp.le (p.zpow _),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.Zone (rank_le _ _)) p.Mp.le⟩

theorem Vbound (i : ℕ) : 0 ≤ p.V i ∧ p.V i ≤ p.baseM*p.C := by
  have := p.Mbound i
  have := p.Mp
  unfold V
  split <;> omega

@[simp] theorem Vzero : p.V 0 = 0 := if_pos (.inl rfl)
@[simp] theorem Vend : p.V p.f = 0 := if_pos (.inr le_rfl)

theorem Vinner {i : ℕ} (a : 0 < i) (b : i < p.f) : p.V i = p.M i := if_neg (by omega)
theorem Vlarge {i : ℕ} (a : 0 < i) (b : i < p.f) :
    100000000*p.F*(p.C*p.W)^2 ≤ p.V i := by
  rw [p.Vinner a b]
  exact p.Mlarge.trans (p.Mbound _).1

theorem Vdrop {i j : ℕ} (a : 0 < i) (b : i < p.f) (h : rank p.d j < rank p.d i) :
    p.Z*p.V j ≤ p.V i := by
  have e : p.V j ≤ p.M j := by
    have := p.Mbound j
    have := p.Mp
    unfold V
    split <;> omega
  rw [p.Vinner a b]
  apply (mul_le_mul_of_nonneg_left e p.zp.le).trans
  rw [M,M,mul_left_comm,← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.Zone h) p.Mp.le

theorem Rbound : 1000000*p.F*p.W ≤ p.R := by
  have := p.Fpos
  unfold R
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (mul_nonneg p.Mp.le (by have := p.cp; omega))) (by positivity)

theorem Rbig : 1000000*p.W ≤ p.R := by
  have e := p.Fbig
  exact (mul_le_mul_of_nonneg_right (by omega : 1000000 ≤ 1000000*p.F)
    (by have := p.wp; omega)).trans p.Rbound

theorem Rpos : 1000000 ≤ p.R := by have := p.Rbig; have := p.wp; omega

theorem Slarge : 1000000*p.R^4 ≤ p.S :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by have := p.Rpos; omega)
    (by decide : 4 ≤ 6)) (by decide)

theorem Sbig : 1000000*p.R^2 ≤ p.S := by
  apply le_trans _ p.Slarge
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by have := p.Rpos; omega)
    (by decide : 2 ≤ 4)) (by decide)

theorem Sp : 0 < p.S := by have := p.Rpos; nlinarith only [p.Sbig,this]

theorem lag_range (i : ℕ) : p.S ≤ p.lag i ∧ p.lag i ≤ p.S*p.C :=
  ⟨le_mul_of_one_le_right p.Sp.le (p.zpow _),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.Zone (Nat.sub_le _ _)) p.Sp.le⟩

theorem length (i : ℕ) : p.S*p.C*p.Z ≤ p.K i := by
  have := p.cp
  have := p.Sp
  have := p.zp
  rw [K,← mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (p.zpow _)

theorem long (i : ℕ) : p.S ≤ p.lag i ∧ p.S ≤ p.K i - p.lag i := by
  have e : p.S ≤ p.S*p.C := le_mul_of_one_le_right p.Sp.le p.cp
  have h := mul_le_mul_of_nonneg_left p.Zpos (p.Sp.le.trans e)
  have u := p.lag_range i
  have v := p.length i
  have a := p.Sp
  exact ⟨u.1,by omega⟩

theorem Klarge (i : ℕ) : p.S ≤ p.K i := by have := p.long i; have := p.Sp; omega

end BDR.Lower.Plan
