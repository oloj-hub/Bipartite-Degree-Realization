import BDR.VisitData

/-!
Every visit is oriented by the original difference of the two counts.
This gives a lower bound on the new absolute difference even if the
exchange reverses its sign. Summing each visit's oriented changes over
the thresholds leaves only the two endpoint values of its excess.
-/

namespace BDR.Sharp
open Finset Exchange

theorem visit_potential {n : ℕ} {R S R' S' : Multiset ℕ} {V : Finset GridVisit}
    {g lo hi : GridVisit → ℕ} {D : GridVisit → ℕ → ℤ} {X : ℕ → Bool}
    (hv : V.Nonempty) (pos : ∀ w ∈ V, 0 < g w) (bound : ∀ w ∈ V, hi w ≤ n)
    (change : ∀ w ∈ V, Change (lo w) (hi w) (g w) (X w.row) (D w))
    (sign : ∀ w ∈ V, ∀ z, lo w ≤ z → z ≤ hi w →
      (X w.row = true → countGE S z < countGE R z) ∧
      (X w.row = false → countGE R z < countGE S z))
    (hr : ∀ z, Exchange.excess R' z - Exchange.excess R z = ∑ w ∈ V, D w z)
    (hs : ∀ z, Exchange.excess S' z - Exchange.excess S z = -(∑ w ∈ V, D w z)) :
    potential n R S < potential n R' S' := by
  let step (w : GridVisit) (i : ℕ) := D w i - D w (i+1)
  let gain (w : GridVisit) (i : ℕ) := if X w.row then step w i else -step w i
  have total (w) (hw : w ∈ V) : ∑ i ∈ range n, gain w i = (g w : ℤ) := by
    have hend := (change w hw).after n (bound w hw)
    have hstart := (change w hw).before 0 (Nat.zero_le _)
    have ht : ∑ i ∈ range n, step w i = D w 0 - D w n := sum_range_sub' (D w) n
    cases hx : X w.row <;> simp [gain, hx, ht, hend, hstart]
  have orient (i : ℕ) (w) (hw : w ∈ V) :
      gain w i = if countGE S (i+1) ≤ countGE R (i+1) then step w i else -step w i := by
    by_cases hl : i+1 ≤ lo w
    · have pre := (change w hw).before
      simp [gain, step, pre i (by omega), pre (i+1) hl]
    by_cases hu : hi w ≤ i
    · have post := (change w hw).after
      simp [gain, step, post i hu, post (i+1) (by omega)]
    have h := sign w hw (i+1) (by omega) (by omega)
    cases hx : X w.row with
    | true => simp [gain, hx, (h.1 hx).le]
    | false => simp [gain, hx, (h.2 hx).not_ge]
  have one (i : ℕ) :
      2 * (∑ w ∈ V, gain w i) ≤
        |countGE R' (i+1) - countGE S' (i+1)| - |countGE R (i+1) - countGE S (i+1)| := by
    have diff : countGE R' (i+1) - countGE S' (i+1) =
        countGE R (i+1) - countGE S (i+1) + 2 * (∑ w ∈ V, step w i) := by
      simp only [step, sum_sub_distrib, ← Exchange.excess_step]
      have := hr i
      have := hr (i+1)
      have := hs i
      have := hs (i+1)
      omega
    rw [sum_congr rfl (orient i)]
    by_cases h : countGE S (i+1) ≤ countGE R (i+1)
    · simp only [if_pos h, abs_of_nonneg (sub_nonneg.mpr h)]
      have := le_abs_self (countGE R' (i+1) - countGE S' (i+1))
      omega
    · simp only [if_neg h, sum_neg_distrib, abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
      have := neg_le_abs (countGE R' (i+1) - countGE S' (i+1))
      omega
  have lower : 2 * (∑ w ∈ V, (g w : ℤ)) ≤ potential n R' S' - potential n R S := by
    rw [sum_congr rfl (fun w hw => (total w hw).symm), sum_comm, Finset.mul_sum,
      potential, potential, ← sum_sub_distrib]
    exact sum_le_sum fun i _ => one i
  have positive : 0 < ∑ w ∈ V, (g w : ℤ) :=
    sum_pos (fun w hw => by have := pos w hw; omega) hv
  omega

end BDR.Sharp
