import BDR.Lower.Locations

/-!
# Reading the path digits

Each axis uses d digits. An integer linear combination of path addresses
with small coefficients vanishes only if the coefficient sum at every
level vanishes separately. The same sum therefore vanishes when the
place values are replaced by the geometric scales.
-/
namespace BDR.Lower

def digits (b : ℤ) (n : ℕ) (f : ℕ → ℤ) := pref n (fun k => f k*b^k)

theorem digits_zero {b : ℤ} {n : ℕ} {f : ℕ → ℤ} (hb : 0 < b)
    (h : ∀ i < n, |f i| < b) (dv : b^n ∣ digits b n f) : ∀ i < n, f i = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let g (i : ℕ) := f (i+1)
    have e : digits b (n+1) f = digits b n g*b + f 0 := by
      unfold digits
      rw [pref_head,← pref_mul']
      simp [pow_succ,mul_assoc,g]
    obtain ⟨a,da⟩ := dv
    rw [e,pow_succ] at da
    have f₀ := small_multiple (a := b) (b := f 0)
      ⟨b^n*a - digits b n g,by linarith only [da]⟩ (h 0 (by omega))
    have v : b^n ∣ digits b n g :=
      ⟨a,mul_right_cancel₀ hb.ne' (by linarith only [da,f₀])⟩
    rintro (_|i) hi
    · exact f₀
    · exact ih (f := g) (fun j hj => h (j+1) (by omega)) v _ (by omega : i < n)

def byAxis (w : Walk) (b : ℕ) (s : Grid) :=
  pref (w.f+1) (fun j => mass w s (2*j+b))

theorem axis_eq (w : Walk) (s : Grid) :
    byAxis w 0 s = past (mass w s) (w.last+1) ∧
    byAxis w 1 s = past (mass w s) (w.last+2) := by
  unfold byAxis past Walk.last
  rw [show (2*w.f+1+1)/2=w.f+1 by omega,show (2*w.f+1+2)/2=w.f+1 by omega,
      show (2*w.f+1+1)%2=0 by omega,show (2*w.f+1+2)%2=1 by omega]
  exact ⟨rfl,rfl⟩

theorem charge_axes (w : Walk) (s : Grid) :
    charge w s = byAxis w 0 s - byAxis w 1 s := by
  rw [← charge_terminal,entering_eq,(axis_eq w s).1,(axis_eq w s).2]

theorem charge_plus (w : Walk) (s t : Grid) :
    charge w (fun i k => s i k+t i k) = charge w s + charge w t := by
  unfold charge mass
  simp only [pref_plus,mul_add]

theorem charge_abs {w : Walk} {s : Grid} {u : ℤ} (h : Limited w s u) :
    |charge w s| ≤ w.B^2*u := by
  have r (i : ℕ) (hi : i < w.last+1) : |eps i*mass w s i| ≤ w.B*u := by
    rw [abs_mul,eps_abs,one_mul]
    exact h.mass_le (by omega)
  rw [sq,mul_assoc]
  exact (pref_abs r).trans (mul_le_mul_of_nonneg_right (by have := w.base; omega)
    (mul_nonneg w.pos.le h.1))

theorem axis_abs {w : Walk} {s : Grid} {u : ℤ} {b : ℕ} (h : Limited w s u) (hb : b ≤ 1) :
    |byAxis w b s| ≤ w.B^2*u := by
  have r (i : ℕ) (hi : i < w.f+1) : |mass w s (2*i+b)| ≤ w.B*u :=
    h.mass_le (by unfold Walk.last; omega)
  rw [sq,mul_assoc]
  have := w.base
  unfold Walk.last at this
  exact (pref_abs r).trans (mul_le_mul_of_nonneg_right (by omega)
    (mul_nonneg w.pos.le h.1))

namespace Tree
variable (T : Tree)

def countDigit (δ : Grid) (b k : ℕ) :=
  byAxis T.w b (fun i t => δ i t * T.route i t k)

def distance (δ : Grid) : Grid :=
  fun i t => δ i t * (T.center i t - T.origin i T.d)

theorem change_basis (δ : Grid) (b : ℕ) (z : ℕ → ℤ) :
    byAxis T.w b (fun i t => δ i t * pref T.d (fun k => T.route i t k*z k)) =
      pref T.d (fun k => T.countDigit δ b k*z k) := by
  have line (i : ℕ) : pref T.w.p (fun t => δ i t * pref T.d (fun k => T.route i t k*z k)) =
      pref T.d (fun k => pref T.w.p (fun t => δ i t*T.route i t k)*z k) := by
    simp only [← pref_mul,← pref_mul',mul_assoc]
    exact pref_comm _ _ _
  unfold countDigit byAxis mass
  simp only [line,← pref_mul']
  exact pref_comm _ _ _

theorem distances (δ : Grid) (b : ℕ) :
    byAxis T.w b (T.distance δ) =
      T.H * pref T.d (fun k => T.countDigit δ b k*T.q (k+1)) := by
  rw [← T.change_basis δ b (fun k => T.q (k+1))]
  unfold byAxis distance mass center
  simp only [T.location,mul_left_comm (δ _ _) T.H,pref_mul]

theorem digits_bound {δ : Grid} (h : Limited T.w δ 1) {b : ℕ} (hb : b ≤ 1) (k : ℕ) :
    |T.countDigit δ b k| < T.w.N := by
  have l : 0 ≤ T.Λ := by have := T.Λbig; have := T.w.pos; omega
  have u : Limited T.w (fun i t => δ i t*T.route i t k) (2*T.Λ) := by
    refine ⟨by omega,?_⟩
    intro i hi t ht
    rw [abs_mul]
    exact (mul_le_mul (h.2 i hi t ht) (T.route_le hi t k) (abs_nonneg _) (by decide)).trans_eq
      (one_mul _)
  apply (axis_abs u hb).trans_lt
  have e := T.w.cap (by decide : 6 ≤ 19)
  have z := T.w.Nbig
  unfold Λ
  linarith only [e,z]

def tagged (δ : Grid) : Grid := fun i t => δ i t * T.tag i t

theorem charge_tag (δ : Grid) :
    charge T.w (T.tagged δ) = T.w.g*T.w.N^3 *
      (digits T.w.N T.d (T.countDigit δ 0) -
        T.w.N^T.d * digits T.w.N T.d (T.countDigit δ 1)) := by
  have ax (b : ℕ) (hb : b ≤ 1) : byAxis T.w b (T.tagged δ) =
      (T.w.g*T.w.N^3 * (if b = 0 then 1 else T.w.N^T.d)) *
      digits T.w.N T.d (T.countDigit δ b) := by
    unfold digits
    rw [← T.change_basis δ b (fun k => T.w.N^k)]
    unfold byAxis mass
    rw [← pref_mul]
    apply pref_eq
    intro j _
    rw [← pref_mul]
    apply pref_eq
    intro t _
    unfold tagged tag word
    rw [show (2*j+b)%2 = b by omega]
    ring
  rw [charge_axes,ax 0 (by decide),ax 1 (by decide)]
  simp only [if_true,if_neg (by decide : (1:ℕ) ≠ 0)]
  ring

end Tree
end BDR.Lower
