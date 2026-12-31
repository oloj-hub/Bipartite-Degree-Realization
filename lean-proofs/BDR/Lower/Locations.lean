import BDR.Lower.Geometry

/-! # Addresses of the intervals and their low-order translations -/
namespace BDR.Lower.Tree

variable (T : Tree)

/-- Position of subtree j with root at level r and h levels above it. -/
def loc (r h j : ℕ) := pref h (fun k => if j.testBit k then T.after (r+k+1) else 0)

theorem loc_left (r : ℕ) {h j : ℕ} (u : j < 2^h) :
    T.loc r (h+1) j = T.loc r h j := by
  unfold loc
  rw [pref_step]
  simp [Nat.testBit_eq_false_of_lt u]

theorem loc_right (r : ℕ) {h j : ℕ} (u : j < 2^h) :
    T.loc r (h+1) (2^h+j) = T.loc r h j + T.after (r+h+1) := by
  unfold loc
  rw [pref_step,Nat.testBit_two_pow_add_eq,Nat.testBit_eq_false_of_lt u]
  exact congrArg (· + T.after (r+h+1)) (pref_eq fun k hk => by
    rw [Nat.testBit_two_pow_add_gt hk])

theorem loc_unit (r h j : ℕ) : T.H ∣ T.loc r h j :=
  pref_dvd (fun _ _ => by split; exact T.after_unit _; exact dvd_zero _)

def center (i t : ℕ) := T.loc 0 T.d t + T.spot i 0

def route (i t k : ℕ) := T.bias i + if t.testBit k then T.Λ else -T.Λ

theorem route_le {i : ℕ} (h : i ≤ T.w.last) (t k : ℕ) :
    |T.route i t k| ≤ 2*T.Λ := T.route_bound h (by split <;> simp)

theorem center_unit (i t : ℕ) : T.H ∣ T.center i t :=
  dvd_add (T.loc_unit _ _ _) (dvd_mul_right _ _)

theorem location (i t r : ℕ) :
    T.loc 0 r t + T.spot i 0 - T.origin i r =
      T.H * pref r (fun k => T.route i t k * T.q (k+1)) := by
  induction r with
  | zero =>
    simpa [loc,sub_eq_zero] using T.spot_eq i 0
  | succ r ih =>
    have d := T.origin_left i r
    unfold loc at ih ⊢
    rw [pref_step,pref_step,Nat.zero_add]
    unfold route at *
    split
    · linarith only [ih,T.origin_right i r]
    · linarith only [ih,d]

def word (i t : ℕ) := pref T.d (fun k => T.route i t k * T.w.N^k)
def tag (i t : ℕ) := T.w.g * T.w.N^3 *
  (if i%2 = 0 then 1 else T.w.N^T.d) * T.word i t

theorem tag_unit (i t : ℕ) : T.w.g ∣ T.tag i t :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

theorem depth_le : (T.d : ℤ) ≤ T.w.B := by
  have h : T.d < 2^T.d := Nat.lt_two_pow_self
  rw [← T.depth] at h
  have := T.w.base
  omega

theorem Npow_pos (i : ℕ) : 0 < T.w.N^i := pow_pos (by have := T.w.Nbig; omega) _

theorem word_bound {i : ℕ} (h : i ≤ T.w.last) (t : ℕ) :
    |T.word i t| ≤ T.w.N^(T.d+1) := by
  have n := T.w.Nbig
  have a : (T.d : ℤ)*(2*T.Λ) ≤ T.w.N := by
    have b := T.depth_le
    have l : 0 ≤ T.Λ := by have := T.Λbig; have := T.w.pos; omega
    have p := mul_le_mul_of_nonneg_right b (show 0 ≤ 2*T.Λ by omega)
    have z := T.w.cap (by decide : 5 ≤ 19)
    unfold Λ at *
    linarith
  have b (k : ℕ) (hk : k < T.d) :
      |T.route i t k * T.w.N^k| ≤ 2*T.Λ*T.w.N^T.d := by
    rw [abs_mul,abs_of_pos (T.Npow_pos _)]
    exact mul_le_mul (T.route_le h _ _) (pow_le_pow_right₀ (by omega) hk.le)
      (T.Npow_pos _).le (by have := T.Λbig; have := T.w.big; omega)
  apply (pref_abs b).trans
  rw [pow_succ',← mul_assoc]
  exact mul_le_mul_of_nonneg_right a (T.Npow_pos _).le

def edit := T.w.g*T.w.N^(2*T.d+4)

theorem tag_bound {i : ℕ} (h : i ≤ T.w.last) (t : ℕ) : |T.tag i t| ≤ T.edit := by
  have := T.w.Nbig
  have z : 0 ≤ T.w.g := by have := T.w.unit; omega
  have b : |(if i%2 = 0 then 1 else T.w.N^T.d)| ≤ T.w.N^T.d := by
    split
    · rw [abs_one]; exact T.Npow_pos _
    · rw [abs_of_pos (T.Npow_pos _)]
  unfold tag
  rw [abs_mul,abs_mul,abs_of_nonneg (mul_nonneg z (T.Npow_pos 3).le)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left b (mul_nonneg z (T.Npow_pos 3).le))
    (T.word_bound h t) (abs_nonneg _) (mul_nonneg (mul_nonneg z (T.Npow_pos 3).le)
    (T.Npow_pos _).le)).trans
  rw [edit,mul_assoc,mul_assoc,← pow_add,← pow_add]
  exact le_of_eq (by congr 2; omega)

end BDR.Lower.Tree
