import BDR.Lower.Meetings

/-! # Coarse bounds for the two low digits -/
namespace BDR.Lower

def Walk.B (w : Walk) : ℤ := 100*(w.last+w.p+10 : ℤ)
def Walk.N (w : Walk) := w.B ^ 20
def Walk.g (w : Walk) := w.B ^ 10

theorem Walk.base (w : Walk) : 1000 ≤ w.B ∧ w.last+2 ≤ w.B ∧ (w.p : ℤ) ≤ w.B := by
  unfold B
  omega

theorem Walk.big (w : Walk) : 1000 ≤ w.B := w.base.1
theorem Walk.pos (w : Walk) : 0 < w.B := by have := w.big; omega

theorem Walk.expand (w : Walk) (n : ℕ) : 1000*w.B^n ≤ w.B^(n+1) := by
  rw [pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left w.big (pow_nonneg w.pos.le _)

theorem Walk.powers (w : Walk) {n m : ℕ} (a : n ≤ m) : w.B^n ≤ w.B^m :=
  pow_le_pow_right₀ (by have := w.big; omega) a

theorem Walk.cap (w : Walk) {n : ℕ} (h : n ≤ 19) : 1000*w.B^n ≤ w.N :=
  (w.expand n).trans (w.powers (by omega))

theorem Walk.unit (w : Walk) : 1000 ≤ w.g ∧ w.B ≤ w.g ∧ 1000*w.g ≤ w.N :=
  ⟨w.big.trans (by simpa [g] using w.powers (by decide : 1 ≤ 10)),
   by simpa [g] using w.powers (by decide : 1 ≤ 10),w.cap (by decide : 10 ≤ 19)⟩

theorem Walk.Nbig (w : Walk) : 1000 ≤ w.N := by have := w.unit; omega

def Limited (w : Walk) (s : Grid) (b : ℤ) : Prop :=
  0 ≤ b ∧ ∀ i ≤ w.last, ∀ t < w.p, |s i t| ≤ b

variable {w : Walk} {s : Grid} {b : ℤ} {i t : ℕ}

theorem SignedSteps.limited (v : w.Valid) (a : SignedSteps w s) : Limited w s w.B := by
  refine ⟨w.pos.le,?_⟩
  intro i hi t ht
  have := a i hi t ht
  have := v.bound i t
  have := w.big
  unfold EitherSign at *
  rw [abs_le]
  omega

namespace Limited

theorem cut (a : Limited w s b) (hi : i ≤ w.last) (ht : t ≤ w.p) :
    |pref t (s i)| ≤ w.B*b :=
  (pref_abs (fun _ h => a.2 _ hi _ (h.trans_le ht))).trans
    (mul_le_mul_of_nonneg_right (by have := w.base; omega) a.1)

theorem mass_le (a : Limited w s b) (hi : i ≤ w.last) :
    |mass w s i| ≤ w.B*b := a.cut hi le_rfl

theorem axis (a : Limited w s b) (hi : i ≤ w.last+1) :
    |past (mass w s) i| ≤ w.B^2*b := by
  rw [sq,mul_assoc]
  exact (past_abs (fun _ h => a.mass_le (by omega))).trans
    (mul_le_mul_of_nonneg_right (by have := w.base; omega) (mul_nonneg w.pos.le a.1))

theorem test (a : Limited w s b) (hi : i < w.last) (ht : t ≤ w.p) :
    |gap w s i t| ≤ w.B^3*b := by
  have a₀ := abs_le.mp (a.axis (show i ≤ w.last+1 by omega))
  have a₁ := abs_le.mp (a.axis (show i+1 ≤ w.last+1 by omega))
  have b₀ := abs_le.mp (a.cut hi.le ht)
  have b₁ := abs_le.mp (a.cut (show i+1 ≤ w.last from hi) ht)
  have l : w.B*b ≤ w.B^2*b :=
    mul_le_mul_of_nonneg_right (by simpa using w.powers (by decide : 1 ≤ 2)) a.1
  have q := mul_le_mul_of_nonneg_right (w.expand 2) a.1
  change 1000*w.B^2*b ≤ w.B^3*b at q
  unfold gap level
  rw [abs_le]
  constructor <;> linarith

theorem score_le (a : Limited w s b) : |score w s| ≤ w.B^5*b := by
  have r (i : ℕ) (hi : i < w.last) (j : ℕ) (hj : j < w.p) :
      |testValue w s i j| ≤ w.B^3*b := by
    unfold testValue
    split
    · exact a.test hi hj
    · rw [abs_zero]; exact mul_nonneg (pow_nonneg w.pos.le _) a.1
  apply (pref_abs (fun i hi => pref_abs (r i hi))).trans
  calc
    _ ≤ w.B*(w.B*(w.B^3*b)) := by
      have := w.base
      have := a.1
      have := w.pos
      gcongr <;> omega
    _ = _ := by ring

end Limited

theorem freq_le (w : Walk) (i t : ℕ) : |freq w i t| ≤ w.B^5 := by
  have p : Limited w (pulse i t) 1 :=
    ⟨by decide,fun _ _ _ _ => by unfold pulse; split <;> decide⟩
  simpa [freq,abs_mul] using p.score_le

theorem Limited.tuned (h : Limited w s w.B) : Limited w (tune w s) (w.B^6) := by
  refine ⟨pow_nonneg w.pos.le _,?_⟩
  intro i hi j hj
  rw [tune,abs_mul,pow_succ]
  exact mul_le_mul (freq_le w i j) (h.2 _ hi _ hj) (abs_nonneg _) (pow_nonneg w.pos.le _)

theorem Limited.small (a : Limited w s w.B) (hi : i < w.last) (ht : t ≤ w.p) :
    1000*|gap w s i t| ≤ w.N ∧ 1000*|gap w (tune w s) i t| ≤ w.N := by
  have h := a.test hi ht
  have l := a.tuned.test hi ht
  rw [← pow_succ] at h
  rw [← pow_add] at l
  exact ⟨(mul_le_mul_of_nonneg_left h (by decide : (0:ℤ) ≤ 1000)).trans (w.cap (by decide)),
    (mul_le_mul_of_nonneg_left l (by decide : (0:ℤ) ≤ 1000)).trans (w.cap (by decide))⟩

end BDR.Lower
