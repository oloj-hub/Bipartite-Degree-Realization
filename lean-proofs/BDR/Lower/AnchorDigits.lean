import BDR.Lower.Pieces

/-! # Reading the four helper labels in an equality of totals -/

namespace BDR.Lower

/-- A signed digit of magnitude below the base cannot cancel a higher digit. -/
theorem peel {a b M : ℤ} (h : a + M*b = 0) (lo : -M < a) (hi : a < M) :
    a = 0 ∧ b = 0 := by
  have pos : 0 < M := by omega
  rcases lt_trichotomy b 0 with p | p | p
  · have := mul_le_mul_of_nonneg_left (show b ≤ -1 by omega) pos.le
    constructor <;> linarith
  · rw [p, mul_zero, add_zero] at h
    exact ⟨h,p⟩
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) pos.le
    constructor <;> linarith

namespace Piece

/-- The choice Q = 1+M^5 lets us read the width discrepancy as a fifth digit. -/
theorem digits {T k M e : ℤ} {a b c d : Tip} {r l : Piece}
    (hM : 100*T^2 = M) (ht : 0 < T)
    (xa : a.label = M) (xb : b.label = M^2) (yc : c.label = M^3) (yd : d.label = M^4)
    (hr : r.Valid T) (hl : l.Valid T)
    (sr : -10*T^2 ≤ r.rest T k 1 a b ∧ r.rest T k 1 a b ≤ 10*T^2)
    (sl : -10*T^2 ≤ l.rest T k (-1) c d ∧ l.rest T k (-1) c d ≤ 10*T^2)
    (nr : num (r.data (M^5+1) T k 1 a b) = M^5+1)
    (nl : num (l.data (M^5+1) T k (-1) c d) = M^5+1+e)
    (h : Gale (shift e (r.data (M^5+1) T k 1 a b)) (l.data (M^5+1) T k (-1) c d)) :
    r.i = r.u*T ∧ r.j = r.v*T ∧ l.i = l.u*T ∧ l.j = l.v*T ∧
    e = l.heads - r.heads := by
  have big : T < M := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ T by omega) ht.le
    nlinarith
  have hq := h.balance
  rw [mass_shift, sum_data _ _ _ _ _ hr, sum_data _ _ _ _ _ hl, nr, nl, xa, xb, yc, yd] at hq
  let z := e + r.heads - l.heads
  let y := (l.v*T-l.j) + M*z
  let x := (l.u*T-l.i) + M*y
  let w := (r.j-r.v*T) + M*x
  let v := (r.i-r.u*T) + M*w
  have eq : (r.rest T k 1 a b - l.rest T k (-1) c d) + M*v = 0 := by
    unfold v w x y z
    linarith only [hq]
  have small : ∀ i j : ℤ, 0 ≤ i → i ≤ T → 0 ≤ j → j ≤ 1 →
      -M < i - j*T ∧ i - j*T < M := by
    intro i j hi hi' hj hj'
    have := mul_le_mul_of_nonneg_right hj' ht.le
    have := mul_nonneg hj ht.le
    constructor <;> linarith
  obtain ⟨_,e₁⟩ := peel eq (by omega) (by omega)
  have h₁ := small _ _ hr.ip hr.il hr.up hr.us
  obtain ⟨d₁,e₂⟩ := peel e₁ h₁.1 h₁.2
  have h₂ := small _ _ hr.jp hr.jl hr.vp hr.vs
  obtain ⟨d₂,e₃⟩ := peel e₂ h₂.1 h₂.2
  have h₃ := small _ _ hl.ip hl.il hl.up hl.us
  obtain ⟨d₃,e₄⟩ := peel e₃ (by omega) (by omega)
  have h₄ := small _ _ hl.jp hl.jl hl.vp hl.vs
  obtain ⟨d₄,e₅⟩ := peel e₄ (by omega) (by omega)
  unfold z at e₅
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

end Piece
end BDR.Lower
