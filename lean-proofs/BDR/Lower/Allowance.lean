import BDR.Lower.Bounds

/-! # The allowed slack at each step boundary -/
namespace BDR.Lower

def pay (w : Walk) (s : Grid) : Grid := fun i t =>
  w.g * (4*w.N + freq w i t) * s i t

def reserve (w : Walk) (i : ℕ) : ℤ :=
  if i < 2 ∨ w.last ≤ i then 0 else w.g*w.N

def pad (w : Walk) (i k : ℕ) :=
  if k = 0 then reserve w i
  else if k = w.p then reserve w (i+2)
  else if needed w i (k-1) then w.g*w.N else w.g*w.N^2

def adjust (w : Walk) (i t : ℕ) := pad w i (t+1) - pad w i t

def expected (w : Walk) (s : Grid) (i k : ℕ) :=
  pad w i k + gap w (pay w s) i k

variable {w : Walk} {s : Grid} {i t : ℕ}

theorem pay_quiet (a : QuietEnds w s) : QuietEnds w (pay w s) :=
  ⟨fun t ht => by simp [pay,a.1 _ ht],fun t ht => by simp [pay,a.2 _ ht]⟩

theorem pay_est (w : Walk) {x : ℤ} (h : |x| ≤ w.B) (i t : ℕ) :
    |w.g * (4*w.N + freq w i t) * x| ≤ w.g*w.N^2 := by
  have gg := w.unit
  have nn := w.Nbig
  have z := abs_le.mp (freq_le w i t)
  have c := w.cap (by decide : 5 ≤ 19)
  have b : |4*w.N + freq w i t| ≤ 5*w.N := by rw [abs_le]; omega
  rw [abs_mul,abs_mul,abs_of_pos (by omega : 0 < w.g),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by omega)
  apply (mul_le_mul b h (abs_nonneg _) (by omega)).trans
  rw [sq,mul_comm 5,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by omega) (by omega)

theorem pay_gap (w : Walk) (s : Grid) (i k : ℕ) :
    gap w (pay w s) i k = w.g*(4*w.N*gap w s i k + gap w (tune w s) i k) := by
  have e : pay w s = fun j l => w.g * (4*w.N * s j l + tune w s j l) := by
    funext j l; unfold pay tune; ring
  rw [e]
  unfold gap level mass
  simp only [pref_mul,pref_plus,past_mul,past_add]
  ring

theorem pay_charge (w : Walk) (s : Grid) :
    charge w (pay w s) = w.g*(4*w.N * charge w s + score w s) := by
  rw [← charge_terminal,entering,pay_gap]
  change w.g*(4*w.N*entering w s (w.last+1) + entering w (tune w s) (w.last+1)) = _
  rw [charge_terminal,charge_terminal,score_eq]

theorem pad_bound (w : Walk) (i k : ℕ) : 0 ≤ pad w i k ∧ pad w i k ≤ w.g*w.N^2 := by
  have := w.unit
  have := w.Nbig
  have t : 0 ≤ w.g*w.N := mul_nonneg (by omega) (by omega)
  have u : w.g*w.N ≤ w.g*w.N^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith only [w.Nbig]) (by omega)
  unfold pad reserve
  split_ifs <;> omega

theorem adjust_le (w : Walk) (i k : ℕ) : |adjust w i k| ≤ w.g*w.N^2 := by
  have := pad_bound w i k
  have := pad_bound w i (k+1)
  rw [abs_le,adjust]
  omega

theorem pad_unit (w : Walk) (i k : ℕ) : w.g ∣ pad w i k := by
  unfold pad reserve
  split_ifs <;> simp

theorem adjust_unit (w : Walk) (i k : ℕ) : w.g ∣ adjust w i k :=
  dvd_sub (pad_unit w _ _) (pad_unit w _ _)

theorem expected_zero (w : Walk) (s : Grid) (i : ℕ) :
    expected w s i 0 = reserve w i + entering w (pay w s) i := by simp [expected,pad,entering]

theorem expected_end (v : w.Valid) (s : Grid) (i : ℕ) :
    expected w s i w.p = expected w s (i+2) 0 := by
  have := v.times
  rw [expected_zero,expected,gap_end]
  simp [pad,show w.p ≠ 0 by omega]

theorem expected_out (z : QuietEnds w s) :
    expected w s 0 0 = 0 ∧ expected w s 1 0 = 0 ∧
    expected w s w.last 0 + expected w s (w.last+1) 0 = 0 := by
  obtain ⟨u,v,e⟩ := (pay_quiet z).enter
  simp only [expected_zero,u,v]
  simp [reserve,e]

theorem expected_cut (w : Walk) (s : Grid) (i k : ℕ) :
    expected w s i k = expected w s i 0 + pref k (pay w s i) -
      pref k (pay w s (i+1)) + pref k (adjust w i) := by
  have h : pref k (adjust w i) = pad w i k - pad w i 0 := pref_diff k (pad w i)
  rw [h,expected,expected,gap_eq w (pay w s) i k]
  unfold entering
  ring

theorem expected_step (w : Walk) (s : Grid) (i k : ℕ) :
    expected w s i (k+1) = expected w s i k + pay w s i k - pay w s (i+1) k + adjust w i k := by
  rw [expected_cut w s i (k+1),expected_cut w s i k]
  simp only [pref_step]
  ring

end BDR.Lower
