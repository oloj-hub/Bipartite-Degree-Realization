import BDR.MarkedGrid
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Real profiles of a balanced exchange

Every token has an integer position. Its contribution to the profile
is affine on each unit interval. Thus checking the two endpoint values
suffices throughout that interval.
-/

namespace BDR.Sharp

namespace GridSelection

def realProfile (p : GridSelection) (pos : ℕ → ℕ) (s : ℝ) : ℝ :=
  (∑ v ∈ p.up, max (s - pos v) 0) - (∑ v ∈ p.down, max (s - pos v) 0)

private theorem linear_part (x k : ℕ) {s : ℝ} (lo : (k : ℝ) ≤ s) (hi : s ≤ (k : ℝ)+1) :
    max (s-x) 0 =
      ((k:ℝ)+1-s) * (↑(k-x : ℕ) : ℝ) + (s-k) * (↑(k+1-x : ℕ) : ℝ) := by
  rcases le_or_gt x k with h|h
  · have small : (x : ℝ) ≤ k := by exact_mod_cast h
    rw [max_eq_left (sub_nonneg.mpr (small.trans lo)), Nat.cast_sub h,
      Nat.cast_sub (by omega : x ≤ k+1), Nat.cast_add, Nat.cast_one]
    ring
  · have large : (k : ℝ)+1 ≤ x := by exact_mod_cast h
    rw [max_eq_right (sub_nonpos.mpr (hi.trans large)), Nat.sub_eq_zero_of_le h.le,
      Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero, mul_zero, add_zero]

theorem realProfile_interpolate (p : GridSelection) (pos : ℕ → ℕ) {k : ℕ} {s : ℝ}
    (lo : (k : ℝ) ≤ s) (hi : s ≤ (k : ℝ)+1) :
    p.realProfile pos s =
      ((k : ℝ)+1-s) * p.profile pos k + (s-k) * p.profile pos (k+1) := by
  simp only [realProfile, profile, linear_part _ k lo hi, Finset.sum_add_distrib,
    ← Finset.mul_sum, Int.cast_sub, Int.cast_sum, Int.cast_natCast]
  ring

theorem realProfile_nat (p : GridSelection) (pos : ℕ → ℕ) (k : ℕ) :
    p.realProfile pos k = p.profile pos k := by
  rw [p.realProfile_interpolate pos (k := k) le_rfl (by linarith)]
  ring

end GridSelection

variable {n H q g : ℕ} {G : MarkedGrid n H q} {w : GridVisit} {p : GridSelection}

theorem MarkedGrid.Realizes.profile_real (h : G.Realizes w p g) {s : ℝ}
    (lo : 0 ≤ s) (hi : s ≤ n) :
    0 ≤ p.realProfile (G.pos w.row) s ∧ p.realProfile (G.pos w.row) s ≤ g := by
  have bound (k : ℕ) (hk : k ≤ n) :
      0 ≤ (p.profile (G.pos w.row) k : ℝ) ∧ (p.profile (G.pos w.row) k : ℝ) ≤ g := by
    exact_mod_cast h.2.2 k hk
  let k := ⌊s⌋₊
  have left : (k : ℝ) ≤ s := Nat.floor_le lo
  have right : s ≤ (k : ℝ)+1 := (Nat.lt_floor_add_one s).le
  rcases (show k ≤ n from Nat.floor_le_of_le hi).eq_or_lt with eq|lt
  · have es : s = k := le_antisymm (by rw [eq]; exact hi) left
    rw [es, p.realProfile_nat]
    exact bound k eq.le
  obtain ⟨a,b⟩ := bound k lt.le
  obtain ⟨c,d⟩ := bound (k+1) lt
  rw [p.realProfile_interpolate _ left right]
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr right) a)
    (mul_nonneg (sub_nonneg.mpr left) c), ?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr right))
    (mul_le_mul_of_nonneg_left d (sub_nonneg.mpr left))).trans ?_
  exact le_of_eq (by ring)

end BDR.Sharp
