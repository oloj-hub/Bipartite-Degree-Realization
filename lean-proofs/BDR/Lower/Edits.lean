import BDR.Lower.Digits

/-! # The two effects of balance in A -/
namespace BDR.Lower.Tree
variable (T : Tree)

theorem low_bound : T.w.g*T.w.N^2 ≤ T.edit :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by have := T.w.Nbig; omega) (by omega))
    (by have := T.w.unit; omega)

theorem edit_big : T.w.g ≤ T.edit := by
  have n := T.Npow_pos 2
  have g := T.w.unit
  exact (le_mul_of_one_le_right (by omega) (by omega)).trans T.low_bound

theorem edit_pos : 0 < T.edit := lt_of_lt_of_le (by have := T.w.unit; omega) T.edit_big

theorem room : 1000*T.w.B^6*T.edit ≤ T.H := by
  have p := T.w.cap (by decide : 6 ≤ 19)
  apply (mul_le_mul_of_nonneg_right p T.edit_pos.le).trans
  rw [edit,mul_left_comm,← pow_succ']
  exact T.Npow (by omega)

theorem spare : 1000*T.w.B^2*T.edit ≤ T.H := by
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (T.w.powers (by decide : 2 ≤ 6)) (by decide : (0:ℤ) ≤ 1000))
    T.edit_pos.le) T.room

theorem edit_small : 1000*T.edit ≤ T.H := by
  have := T.w.big
  have h : 1 ≤ T.w.B^2 := one_le_pow₀ (by omega)
  exact (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by decide : (0:ℤ) ≤ 1000) h) T.edit_pos.le).trans T.spare

theorem pay_bound {s : Grid} (lim : Limited T.w s T.w.B) {i t : ℕ} (hi : i ≤ T.w.last)
    (ht : t < T.w.p) : |pay T.w s i t| ≤ T.edit :=
  (pay_est T.w (lim.2 i hi t ht) _ _).trans T.low_bound

theorem pay_small {s : Grid} (lim : Limited T.w s T.w.B) :
    |charge T.w (pay T.w s)| < T.w.g*T.w.N^3 := by
  have g := T.w.unit
  have n := T.w.Nbig
  have z : 0 < T.w.g*T.w.N^2 := mul_pos (by omega) (T.Npow_pos 2)
  have a : Limited T.w (pay T.w s) (T.w.g*T.w.N^2) :=
    ⟨z.le,fun i hi t ht => pay_est _ (lim.2 i hi t ht) _ _⟩
  have m : T.w.B^2 < T.w.N := by have := T.w.cap (by decide : 2 ≤ 19); omega
  apply (charge_abs a).trans_lt
  rw [show T.w.g*T.w.N^3 = T.w.N*(T.w.g*T.w.N^2) by ring]
  exact mul_lt_mul_of_pos_right m z

theorem tag_limited {δ : Grid} (h : Limited T.w δ 1) :
    Limited T.w (T.tagged δ) T.edit := by
  refine ⟨T.edit_pos.le,?_⟩
  intro i hi t ht
  rw [tagged,abs_mul]
  exact (mul_le_mul (h.2 _ hi _ ht) (T.tag_bound hi t) (abs_nonneg _) (by decide)).trans_eq
    (one_mul _)

def change (δ s : Grid) : Grid := fun i t => T.tagged δ i t + pay T.w s i t

theorem change_limited {δ s : Grid} (h : Limited T.w δ 1) (lim : Limited T.w s T.w.B) :
    Limited T.w (T.change δ s) (2*T.edit) := by
  refine ⟨by have := T.edit_pos; omega,?_⟩
  intro i hi t ht
  unfold change
  rw [two_mul]
  exact (abs_add_le _ _).trans (add_le_add ((T.tag_limited h).2 _ hi _ ht)
    (T.pay_bound lim hi ht))

theorem recover_digits {δ : Grid} (h : Limited T.w δ 1)
    (e : charge T.w (T.tagged δ) = 0) :
    ∀ b ≤ 1, byAxis T.w b (T.distance δ) = 0 := by
  rw [T.charge_tag] at e
  have nz := mul_pos (show 0 < T.w.g by have := T.w.unit; omega) (T.Npow_pos 3)
  have f := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left nz.ne')
  have n : 0 < T.w.N := by have := T.w.Nbig; omega
  have even := digits_zero (f := T.countDigit δ 0) (n := T.d) n
    (fun i _ => T.digits_bound h (by decide : 0 ≤ 1) i) (by rw [f]; exact dvd_mul_right _ _)
  have zero : digits T.w.N T.d (T.countDigit δ 0) = 0 :=
    pref_zeros (fun i hi => by rw [even i hi,zero_mul])
  rw [zero,eq_comm] at f
  have odd := digits_zero (f := T.countDigit δ 1) (n := T.d) n
    (fun i _ => T.digits_bound h (le_refl 1) i)
    (by rw [(mul_eq_zero.mp f).resolve_left (T.Npow_pos _).ne']; exact dvd_zero _)
  intro b hb
  rw [T.distances]
  have bits : ∀ k < T.d, T.countDigit δ b k = 0 := by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · exact even
    · exact odd
  rw [pref_zeros (show ∀ k < T.d, T.countDigit δ b k*T.q (k+1) = 0 from
    fun k hk => by rw [bits k hk,zero_mul]),mul_zero]

theorem separate_changes {δ s : Grid} (h : Limited T.w δ 1) (lim : Limited T.w s T.w.B)
    (e : T.H ∣ charge T.w (T.change δ s)) :
    charge T.w (pay T.w s) = 0 ∧ ∀ b ≤ 1, byAxis T.w b (T.distance δ) = 0 := by
  have u := charge_abs (T.change_limited h lim)
  have z := small_multiple e (by linarith only [u,T.spare,T.Hpos])
  unfold change at z
  rw [charge_plus] at z
  have dv : T.w.g*T.w.N^3 ∣ charge T.w (T.tagged δ) :=
    by rw [T.charge_tag]; exact dvd_mul_right _ _
  have ll := small_multiple (show T.w.g*T.w.N^3 ∣ charge T.w (pay T.w s) by
    rw [show charge T.w (pay T.w s) = -charge T.w (T.tagged δ) by omega]; exact dvd_neg.mpr dv)
    (T.pay_small lim)
  exact ⟨ll,T.recover_digits h (by omega)⟩

end BDR.Lower.Tree
