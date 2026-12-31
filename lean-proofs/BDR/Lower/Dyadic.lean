import BDR.Lower.WriteStrips

/-!
# The binary subdivision of the chain

Use half-open intervals [a,b). They contain columns Y_a through
Y_(b-1), with one row group X_i between Y_(i-1) and Y_i.
An index is ranked by its largest power-of-two divisor, truncated
at the depth d. For an end group use the larger of its two ranks.
-/
namespace BDR.Lower

def rank (d j : ℕ) := Nat.findGreatest (fun k => 2^k ∣ j) d
def endRank (d j : ℕ) := max (rank d j) (rank d (j+1))

variable {a b d t i j : ℕ}

theorem rank_le (d j : ℕ) : rank d j ≤ d := Nat.findGreatest_le _
theorem endRank_le (d j : ℕ) : endRank d j ≤ d :=
  max_le (rank_le _ _) (rank_le _ _)

theorem rank_iff : t ≤ rank d j ↔ t ≤ d ∧ 2^t ∣ j := by
  refine ⟨fun h => ⟨h.trans (rank_le _ _),(pow_dvd_pow 2 h).trans ?_⟩,
    fun h => Nat.le_findGreatest h.1 h.2⟩
  exact Nat.findGreatest_spec (P := fun k => 2^k ∣ j) (Nat.zero_le d) (by simp)

structure Aligned (d a b t : ℕ) : Prop where
  depth : t ≤ d
  start : 2^t ∣ a
  length : a+2^t = b

namespace Aligned
theorem stop (h : Aligned d a b t) : 2^t ∣ b :=
  h.length ▸ dvd_add h.start (dvd_refl _)

theorem inner (h : Aligned d a b t) (l : a < j) (r : j < b) :
    rank d j < t := by
  by_contra! e
  have u := Nat.le_of_dvd (show 0 < j-a by omega) (Nat.dvd_sub (rank_iff.mp e).2 h.start)
  have := h.length
  omega

theorem interior (h : Aligned d a b t) (l : a < j) (r : j+1 < b) :
    endRank d j < t :=
  max_lt (h.inner l (by omega)) (h.inner (by omega) r)

theorem halves (h : Aligned d a b (t+1)) (m : a+2^t = i) :
    Aligned d a i t ∧ Aligned d i b t ∧ rank d i = t := by
  have u := h.depth
  have v := h.length
  rw [pow_succ] at v
  have p : 0 < (2:ℕ)^t := by positivity
  have l : Aligned d a i t :=
    ⟨by omega,(pow_dvd_pow _ (Nat.le_succ _)).trans h.start,m⟩
  have r : Aligned d i b t := ⟨by omega,l.stop,by omega⟩
  exact ⟨l,r,le_antisymm (Nat.le_of_lt_succ (h.inner (by omega) (by omega)))
    (rank_iff.mpr ⟨r.depth,r.start⟩)⟩

theorem ends (h : Aligned d a b (t+1)) (m : a+2^t = i) (ht : 0 < t) :
    t < endRank d a ∧ endRank d (i-1) = t ∧ endRank d i = t ∧ t < endRank d (b-1) := by
  obtain ⟨l,r,p⟩ := h.halves m
  have u := r.length
  have e : 1 < (2:ℕ)^t := one_lt_pow₀ (by decide) ht.ne'
  unfold endRank
  rw [show i-1+1 = i by omega,show b-1+1 = b by omega,p]
  exact ⟨lt_of_lt_of_le (show t < rank d a from rank_iff.mpr ⟨h.depth,h.start⟩) (le_max_left _ _),
    max_eq_right (l.inner (by omega) (by omega)).le,
    max_eq_left (r.inner (by omega) (by omega)).le,
    lt_of_lt_of_le (show t < rank d b from rank_iff.mpr ⟨h.depth,h.stop⟩) (le_max_right _ _)⟩
end Aligned

end BDR.Lower
