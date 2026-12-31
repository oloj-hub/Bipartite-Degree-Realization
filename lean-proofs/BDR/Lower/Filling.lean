import BDR.Lower.Edits

/-!
# Filling one side of a square tile

Place all but two coordinates four or five units of the current scale
from their reference point. The pinned coordinate carries the remainder.
The last coordinate, at the reference point, is available for a step.
-/
namespace BDR.Lower.Tree
open Multiset
variable (T : Tree)

def bonus (s : ℕ) := 4*T.side s*T.tailSum s + 4*T.q s
def high (s : ℕ) := T.bonus s / T.q s
def rem (s : ℕ) := T.bonus s % T.q s
def low (s : ℕ) := T.side s - 2 - T.high s

theorem remainder (s : ℕ) : 0 ≤ T.rem s ∧ T.rem s < T.q s ∧
    T.rem s + T.q s * T.high s = T.bonus s :=
  ⟨Int.emod_nonneg _ (T.qpos _).ne',Int.emod_lt_of_pos _ (T.qpos _),Int.emod_add_mul_ediv _ _⟩

theorem counts (s : ℕ) :
    0 ≤ T.low s ∧ 0 ≤ T.high s ∧ T.low s + T.high s = T.side s - 2 := by
  have n := T.side_big s
  have p := T.qpos s
  have z := T.sum_bounds s
  have e := T.remainder s
  have a := mul_le_mul_of_nonneg_left z.2 (show 0 ≤ T.side s by omega)
  have b := mul_le_mul_of_nonneg_right n p.le
  have h : 0 ≤ T.high s := Int.ediv_nonneg
    (add_nonneg (mul_nonneg (by omega) z.1) (by omega)) p.le
  refine ⟨?_,h,by unfold low; omega⟩
  apply nonneg_of_mul_nonneg_left _ p
  unfold bonus at e
  unfold low
  linarith

def atScale (i : ℕ) (u : ℤ) (s : ℕ) (k : ℤ) :=
  T.spot i s + T.H*u*k*T.q s

def markers (i : ℕ) (u : ℤ) (s : ℕ) : Bag :=
  copies (T.low s) (T.atScale i u s 4) + copies (T.high s) (T.atScale i u s 5)

def pinAt (i : ℕ) (u : ℤ) (s : ℕ) := T.atScale i u s 4 + T.H*u*T.rem s

def face (i : ℕ) (u : ℤ) (s : ℕ) (x y : ℤ) : Bag :=
  {T.pinAt i u s + x} + T.markers i u s + {T.spot i s + y}

theorem marker_num (i : ℕ) (u : ℤ) (s : ℕ) :
    num (T.markers i u s) = T.side s - 2 := by
  rw [markers,num_add,num_copies (T.counts s).1,num_copies (T.counts s).2.1]
  exact (T.counts s).2.2

theorem face_num (i : ℕ) (u : ℤ) (s : ℕ) (x y : ℤ) :
    num (T.face i u s x y) = T.side s := by simp only [face,num_add,num_one,marker_num]; ring

theorem face_sum (i : ℕ) (u : ℤ) (s : ℕ) (x y : ℤ) :
    (T.face i u s x y).sum =
    T.side s*(T.spot i s + T.H*u*4*T.span s) + x + y := by
  have h := congrArg (T.H*u*·) (T.remainder s).2.2
  unfold bonus at h
  simp only [face,markers,sum_add,sum_singleton,mass_copies (T.counts s).1,
    mass_copies (T.counts s).2.1,pinAt,atScale,span_eq]
  unfold low
  linarith only [h]

theorem face_defect (i s : ℕ) (x y r t : ℤ) :
    defect (T.face i (eps i) s x y) (T.face (i+1) (eps i) s r t) = x + y + r + t := by
  rw [defect,T.face_num,T.face_num,T.face_sum,T.face_sum]
  have h := congrArg (T.side s*T.H*T.span s*·) (T.bias_add i)
  unfold side at h ⊢
  unfold spot
  linarith only [h]

theorem center_band {i : ℕ} (hi : i ≤ T.w.last) (s : ℕ) {y : ℤ}
    (hy : |y| ≤ 6*T.H*T.q s) : Mid (T.side s) (T.spot i s + y) := by
  have g := T.Hpos
  have a := T.span_bounds s
  have b := T.bias_bound hi
  have c := T.half_bounds s
  have h := T.w.big
  have p := T.qpos s
  have n : 0 ≤ T.H := by omega
  have z : |T.H*T.bias i*T.span s| ≤ T.H*T.w.B*(2*T.q s) := by
    rw [abs_mul,abs_mul,abs_of_nonneg n,abs_of_pos (T.span_pos _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left b n) a.2 (T.span_pos _).le
      (mul_nonneg n T.w.pos.le)
  have l := mul_le_mul_of_nonneg_left c.1 n
  have m := mul_le_mul_of_nonneg_right h (show 0 ≤ T.H*T.q s from mul_nonneg n p.le)
  have u := abs_le.mp z
  have v := abs_le.mp hy
  unfold Mid side spot
  constructor <;> linarith only [l,m,u,v]

theorem edited_face {i : ℕ} (hi : i ≤ T.w.last) {u : ℤ} (hu : |u| = 1) (s : ℕ)
    {x y : ℤ} (hx : |x| ≤ T.H) (hy : |y| ≤ T.H) :
    Middle (T.face i u s x y) (T.side s) := by
  have h := T.Hpos
  have p := T.qpos s
  have b : T.H ≤ T.H*T.q s := le_mul_of_one_le_right (by omega) p
  have c (k : ℤ) (hk : 0 ≤ k) : |T.H*u*k*T.q s| = k*T.H*T.q s := by
    simp only [abs_mul,hu,abs_of_nonneg hk,abs_of_pos p,abs_of_pos (show 0 < T.H by omega)]
    ring
  have d : |T.H*u*T.rem s| ≤ T.H*T.q s := by
    simp only [abs_mul,hu,abs_of_nonneg (T.remainder s).1,abs_of_pos (show 0 < T.H by omega),mul_one]
    exact mul_le_mul_of_nonneg_left (T.remainder s).2.1.le (by omega)
  unfold face markers
  refine Middle.add (Middle.add (Middle.single ?_) (Middle.add
    (Middle.rep ?_) (Middle.rep ?_))) (Middle.single ?_)
  · unfold pinAt atScale
    rw [add_assoc,add_assoc]
    apply T.center_band hi
    apply (abs_add_le _ _).trans
    apply (add_le_add (le_of_eq (c 4 (by decide))) ((abs_add_le _ _).trans (add_le_add d hx))).trans
    linarith only [b]
  · exact T.center_band hi s ((c 4 (by decide)).trans_le (by linarith))
  · exact T.center_band hi s ((c 5 (by decide)).trans_le (by linarith))
  · exact T.center_band hi s (hy.trans (by linarith))

theorem marker_unit (i : ℕ) (u : ℤ) (s : ℕ) : UnitBag T.H (T.markers i u s) := by
  have p (k) : T.H ∣ T.atScale i u s k :=
    dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  intro x h
  rcases mem_add.mp h with a|a <;> rw [eq_of_mem_replicate a] <;> apply p

end BDR.Lower.Tree
