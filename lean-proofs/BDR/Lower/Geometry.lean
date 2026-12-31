import BDR.Lower.Scales

/-!
# Equal-sized intervals on all lines

At level s, leave a middle tile between two copies of the lower levels.
Each line uses its own reference point in this interval. Its displacement
from the middle is proportional to the *sum* of the scales up to s. Thus
the displacement from parent to child is a multiple of one scale.
-/
namespace BDR.Lower.Tree
variable (T : Tree)

def tailSum (s : ℕ) := pref s T.q
def span (s : ℕ) := T.tailSum (s+1)
def half (s : ℕ) := T.Λ * (T.q s - T.tailSum s)
def side (s : ℕ) := 2*T.H*T.half s
def before (s : ℕ) := 2*T.H*T.Λ*T.tailSum s
def after (s : ℕ) := 2*T.H*T.Λ*T.q s
def width (s : ℕ) := 2*T.H*T.Λ*T.span s
def L := T.width T.d

def bias (i : ℕ) := eps i * (8*((T.w.last : ℤ)+1-i))
def origin (i s : ℕ) := T.H*(T.Λ-T.bias i)*T.span s
def spot (i s : ℕ) := T.H * (T.half s - T.bias i*T.span s)

theorem bias_add (i : ℕ) : T.bias i + T.bias (i+1) = 8*eps i := by
  simp only [bias,eps_next,Nat.cast_add,Nat.cast_one]
  ring

theorem bias_bound {i : ℕ} (hi : i ≤ T.w.last) : |T.bias i| ≤ T.w.B := by
  rw [bias,abs_mul,eps_abs,one_mul,abs_le]
  unfold Walk.B
  omega

theorem route_bound {i : ℕ} (hi : i ≤ T.w.last) {z : ℤ} (hz : z = T.Λ ∨ z = -T.Λ) :
    |T.bias i + z| ≤ 2*T.Λ := by
  have := abs_le.mp (T.bias_bound hi)
  have := T.Λbig
  have := T.w.big
  rw [abs_le]
  omega

@[simp] theorem tail_zero : T.tailSum 0 = 0 := by simp [tailSum]
@[simp] theorem span_zero : T.span 0 = 1 := by
  change pref (0+1) T.q = 1
  rw [pref_step,pref_zero,T.q_zero,zero_add]

theorem span_eq (s : ℕ) : T.span s = T.tailSum s + T.q s := pref_step _ _

theorem sum_bounds (s : ℕ) : 0 ≤ T.tailSum s ∧ 1000*T.tailSum s ≤ T.q s := by
  induction s with
  | zero => simp
  | succ s ih =>
    change 0 ≤ T.span s ∧ 1000*T.span s ≤ T.q (s+1)
    rw [T.span_eq]
    have g := T.times s
    have := T.qpos s
    have a := mul_le_mul_of_nonneg_right T.Hpos this.le
    constructor <;> linarith

theorem span_bounds (s : ℕ) : T.q s ≤ T.span s ∧ T.span s ≤ 2*T.q s := by
  have := T.sum_bounds s
  rw [T.span_eq]
  omega

theorem span_pos (s : ℕ) : 0 < T.span s := (T.qpos _).trans_le (T.span_bounds s).1

theorem half_bounds (s : ℕ) :
    500*T.w.B*T.q s ≤ T.half s ∧ T.half s ≤ T.Λ*T.q s := by
  have l := T.Λbig
  have t := T.sum_bounds s
  have := T.qpos s
  have := T.w.big
  unfold half
  constructor
  · have p := mul_le_mul l (show T.q s ≤ 2*(T.q s-T.tailSum s) by omega)
      (T.qpos s).le (by omega)
    linarith
  · exact mul_le_mul_of_nonneg_left (by omega) (by omega)

theorem half_big (s : ℕ) : 500000*T.q s ≤ T.half s := by
  linarith only [(T.half_bounds s).1,mul_le_mul_of_nonneg_right T.w.big (T.qpos s).le]

theorem side_big (s : ℕ) : 1000 ≤ T.side s := by
  have := T.half_big s
  have := T.qpos s
  unfold side
  exact (show (1000 : ℤ) ≤ 1000*1 by decide).trans
    (mul_le_mul (by have := T.Hpos; omega) (by omega) (by decide) (by have := T.Hpos; omega))

theorem side_upper (s : ℕ) : T.side s ≤ 2*T.H*T.Λ*T.q s := by
  rw [side,mul_assoc (2*T.H)]
  exact mul_le_mul_of_nonneg_left (T.half_bounds s).2 (by have := T.Hpos; omega)

@[simp] theorem side_zero : T.side 0 = T.width 0 := by simp [side,width,half]
@[simp] theorem before_zero : T.before 0 = 0 := by simp [before]
@[simp] theorem before_next (s : ℕ) : T.before (s+1) = T.width s := rfl

theorem after_eq (s : ℕ) : T.after s = T.before s + T.side s := by
  unfold after before side half
  ring

theorem width_eq (s : ℕ) : T.width s = T.after s + T.before s := by
  unfold width after before
  rw [T.span_eq]
  ring

theorem width_step (s : ℕ) :
    T.width (s+1) = T.width s + T.side (s+1) + T.width s := by
  rw [T.width_eq (s+1),T.after_eq,T.before_next]

theorem width_big (s : ℕ) : T.H ≤ T.width s := by
  have := T.Λbig
  have := T.w.big
  have := T.Hpos
  have := T.span_pos s
  unfold width
  exact (show T.H ≤ 2*T.H by omega).trans
    ((le_mul_of_one_le_right (by omega : 0 ≤ 2*T.H) (by omega : 1 ≤ T.Λ)).trans
      (le_mul_of_one_le_right (mul_nonneg (by omega) (by omega)) (by omega)))

theorem spot_eq (i s : ℕ) : T.before s + T.spot i s = T.origin i s := by
  unfold spot before half origin
  rw [T.span_eq]
  ring

theorem origin_left (i s : ℕ) :
    T.origin i s - T.origin i (s+1) = T.H*(T.bias i + -T.Λ)*T.q (s+1) := by
  unfold origin
  rw [T.span_eq (s+1)]
  change _ - _ * (T.span s + _) = _
  ring

theorem origin_right (i s : ℕ) :
    T.after (s+1)+T.origin i s - T.origin i (s+1) = T.H*(T.bias i+T.Λ)*T.q (s+1) := by
  have e := T.origin_left i s
  unfold after
  linarith

theorem side_unit (s : ℕ) : T.H ∣ T.side s := by
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem width_unit (s : ℕ) : T.H ∣ T.width s :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

theorem after_unit (s : ℕ) : T.H ∣ T.after s :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

end BDR.Lower.Tree
