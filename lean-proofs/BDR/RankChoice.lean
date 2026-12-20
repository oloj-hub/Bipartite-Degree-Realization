import BDR.Necessity
import BDR.Staircase

/-!
# From the row inequalities to the greedy staircase

The one-step differences of the slack count degrees at or above a threshold.
These counts decrease as the threshold increases, so the staircase
construction applies whenever each row contains an admissible point.
-/

open Finset Relation

namespace BDR

variable {n : ℕ} {d : Fin n → ℕ} {s : Finset (Fin n)}

/-- The degree bound used at the first corner follows from simplicity. -/
theorem Realizable.degree_lt (h : Realizable d) (v : Fin n) : d v < n := by
  obtain ⟨G, _, hd⟩ := h
  have hs : G.neighborSet v ⊂ Set.univ :=
    Set.ssubset_univ_iff_nonempty_compl.mpr ⟨v, by simp⟩
  simpa [hd] using Set.ncard_lt_ncard hs

/-- Count entries at or above the given threshold. -/
def rankCount (d : Fin n → ℕ) (s : Finset (Fin n)) (i : ℕ) : ℕ :=
  (s.filter (fun v => i ≤ d v)).card

/-- Slack at a grid point, computed in the integers to retain the sign. -/
def rankSlack (d : Fin n → ℕ) (s : Finset (Fin n)) (x y : ℕ) : ℤ :=
  ((∑ i ∈ s, d i : ℕ) : ℤ) - ↑(x * y) - ↑(excess d s x) - ↑(excess d sᶜ y)

theorem rankSlack_nonneg (d : Fin n → ℕ) (s : Finset (Fin n)) (x y : ℕ) :
    0 ≤ rankSlack d s x y ↔
      x * y + excess d s x + excess d sᶜ y ≤ ∑ i ∈ s, d i := by
  unfold rankSlack
  omega

theorem rankCount_antitone (d : Fin n → ℕ) (s : Finset (Fin n)) :
    Antitone (rankCount d s) := by
  intro i j hij
  apply card_le_card
  intro v hv
  obtain ⟨hvs, hj⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hvs, hij.trans hj⟩

theorem rankCount_le (d : Fin n → ℕ) (s : Finset (Fin n)) (i : ℕ) :
    rankCount d s i ≤ n := by
  unfold rankCount
  simpa using card_le_univ (s.filter (fun v => i ≤ d v))

/-- Increasing the cutoff by one loses a unit at each entry above it. -/
theorem excess_rank_step (d : Fin n → ℕ) (s : Finset (Fin n)) (i : ℕ) :
    excess d s i = excess d s (i + 1) + rankCount d s (i + 1) := by
  unfold excess rankCount
  rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  split <;> omega

theorem rankSlack_left (d : Fin n → ℕ) (s : Finset (Fin n)) (x y : ℕ) :
    rankSlack d s x y - rankSlack d s (x + 1) y = (y : ℤ) - rankCount d s (x + 1) := by
  have h := excess_rank_step d s x
  unfold rankSlack
  rw [Nat.succ_mul]
  omega

theorem rankSlack_up (d : Fin n → ℕ) (s : Finset (Fin n)) (x y : ℕ) :
    rankSlack d s x (y + 1) - rankSlack d s x y = (rankCount d sᶜ (y + 1) : ℤ) - x := by
  have h := excess_rank_step d sᶜ y
  unfold rankSlack
  rw [Nat.mul_succ]
  omega

theorem rankSlack_start (hd : ∀ v, d v < n)
    (hs : (∑ i ∈ s, d i) = ∑ i ∈ sᶜ, d i) : rankSlack d s n 0 = 0 := by
  have he : excess d s n = 0 := sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (hd i).le
  simp [rankSlack, he, hs, show excess d sᶜ 0 = ∑ i ∈ sᶜ, d i by simp [excess]]

/-- A split satisfying the row inequalities admits a greedy path. -/
theorem greedy_path_of_rows (hd : ∀ v, d v < n)
    (hs : (∑ i ∈ s, d i) = ∑ i ∈ sᶜ, d i)
    (rows : ∀ y ≤ n, ∃ x ≤ n,
      x * y + excess d s x + excess d sᶜ y ≤ ∑ i ∈ s, d i) :
    ∃ e, ReflTransGen (greedyStep n (rankSlack d s)) ((n, 0), true) ((0, n), e) := by
  have start : 0 ≤ rankSlack d s n 0 := (rankSlack_start hd hs).ge
  have hr : ∀ y ≤ n, ∃ x ≤ n, 0 ≤ rankSlack d s x y := by
    simpa only [rankSlack_nonneg] using rows
  exact greedy_staircase_with_direction
    (rankCount_antitone d s) (rankCount_antitone d sᶜ) (fun i _ => rankCount_le d s i)
    (fun x y _ _ => rankSlack_left d s x y) (fun x y _ _ => rankSlack_up d s x y) hr start

end BDR
