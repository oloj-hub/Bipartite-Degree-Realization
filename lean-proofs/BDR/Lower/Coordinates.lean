import BDR.Lower.GapRanks

/-! # The common coordinate system for A and B -/
namespace BDR.Lower.Plan
variable (p : Plan)

def left (i : ℕ) := pref i (fun j => p.w+p.K j)
def right (i : ℕ) := p.left i + p.w
def bottom (i : ℕ) := pref i (fun j => p.T + p.g + p.V (j+1))
def top (i : ℕ) := p.bottom i + p.T
def probe (i : ℕ) := p.left (i+1) - p.lag i
def m := p.right p.f
def start := p.left 1
def ra := p.top p.f
def rb := p.top (p.f-1)

@[simp] theorem left_zero : p.left 0 = 0 := pref_zero _
@[simp] theorem bottom_zero : p.bottom 0 = 0 := pref_zero _
theorem left_next (i : ℕ) : p.left (i+1) = p.right i + p.K i := by
  rw [left,pref_step,← add_assoc]; rfl

theorem bottom_next (i : ℕ) : p.bottom (i+1) = p.top i + p.g + p.V (i+1) := by
  rw [bottom,pref_step,← add_assoc,← add_assoc]; rfl

theorem last_gap : p.bottom p.f = p.rb+p.g := by
  have h := p.bottom_next (p.f-1)
  rw [Nat.sub_add_cancel (by have := p.many; omega),Vend,add_zero] at h
  exact h

theorem bottom_before {i : ℕ} (h : 0 < i) :
    p.bottom i = p.top (i-1) + p.g + p.V i := by
  simpa [Nat.sub_add_cancel h] using p.bottom_next (i-1)

theorem left_pos (i : ℕ) : 0 ≤ p.left i :=
  pref_nonneg (fun j _ => add_nonneg p.coarse.2.1.le (p.Sp.le.trans (p.Klarge j)))

theorem bottom_pos (i : ℕ) : 0 ≤ p.bottom i := by
  have := p.gp
  have := p.sizes
  exact pref_nonneg (fun j _ => by have := p.Vbound (j+1); omega)

theorem top_pos (i : ℕ) : 0 ≤ p.top i := by
  have := p.bottom_pos i
  have := p.sizes
  have := p.gp
  unfold top
  omega

theorem stepX (i : ℕ) : p.right i < p.left (i+1) := by
  rw [left_next]
  have := p.Sp
  have := p.Klarge i
  omega

theorem stepY (i : ℕ) : p.top i < p.bottom (i+1) := by
  rw [bottom_next]
  have := p.gp
  have := p.Vbound (i+1)
  omega

theorem left_mono {i j : ℕ} (h : i ≤ j) : p.left i ≤ p.left j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans ((le_add_of_nonneg_right p.coarse.2.1.le).trans (p.stepX _).le)

theorem right_mono {i j : ℕ} (h : i ≤ j) : p.right i ≤ p.right j :=
  add_le_add_left (p.left_mono h) _

theorem bottom_mono {i j : ℕ} (h : i ≤ j) : p.bottom i ≤ p.bottom j := by
  have a : 0 ≤ p.T := by have := p.sizes; have := p.gp; omega
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans ((le_add_of_nonneg_right a).trans (p.stepY _).le)

theorem top_mono {i j : ℕ} (h : i ≤ j) : p.top i ≤ p.top j :=
  add_le_add_left (p.bottom_mono h) _

theorem probe_at (i : ℕ) : p.right i ≤ p.probe i ∧ p.probe i ≤ p.left (i+1) := by
  have := p.long i
  have := p.Sp
  rw [probe,left_next]
  omega

theorem rows : p.ra+p.rb ≤ p.R := by
  let k := p.baseM*p.C+p.W
  have a := p.Vbound 0
  have b := p.coarse
  have e := p.gp
  have v := p.top_mono (Nat.sub_le p.f 1)
  have h : p.bottom p.f ≤ (p.f:ℤ)*k := pref_bound (fun j _ => by
    have := p.Vbound (j+1)
    unfold k
    omega)
  unfold ra rb
  apply le_trans (add_le_add le_rfl v)
  unfold top
  have e₀ : p.T ≤ k := by unfold k; omega
  have d : 0 ≤ p.F*k := mul_nonneg p.Fpos (by unfold k; omega)
  change _ ≤ 1000000*p.F*k
  unfold F at *
  linarith only [h,e₀,d]

theorem leftUnit (i : ℕ) : p.g ∣ p.left i :=
  pref_dvd (fun j _ => dvd_add p.wUnit (p.Kunit j))
theorem rightUnit (i : ℕ) : p.g ∣ p.right i := dvd_add (p.leftUnit i) p.wUnit
theorem bottomUnit (i : ℕ) : p.g ∣ p.bottom i :=
  pref_dvd (fun j _ => dvd_add (dvd_add p.Tunit (dvd_refl _)) (p.Vunit (j+1)))
theorem topUnit (i : ℕ) : p.g ∣ p.top i := dvd_add (p.bottomUnit i) p.Tunit
theorem probeUnit (i : ℕ) : p.g ∣ p.probe i := dvd_sub (p.leftUnit _) (p.lagUnit _)

end BDR.Lower.Plan
