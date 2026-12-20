import BDR.Labels

namespace BDR.Sharp

open Finset

variable {n : ℕ}

/-- There is no improving step inside the block. The two counts include
and exclude vertices of degree exactly `x`, respectively. -/
def Peak (L U x y : Grade n) (left right : ℕ) : Prop :=
  (x = L ∨ y.val ≤ left) ∧ (x = U ∨ right ≤ y.val)

/-- A minimizer of the penalty passes both one-step tests. -/
theorem exists_peak (d : Fin n → ℕ) (s : Finset (Fin n)) (L U y : Grade n)
    (hLU : L ≤ U) :
    ∃ x : Grade n, L ≤ x ∧ x ≤ U ∧ Peak L U x y
      (s.filter fun v => x.val ≤ d v).card (s.filter fun v => x.val < d v).card := by
  let I := univ.filter (fun i : Grade n => L ≤ i ∧ i ≤ U)
  have hI : I.Nonempty := ⟨L, mem_filter.mpr ⟨mem_univ _, le_rfl, hLU⟩⟩
  obtain ⟨x, hx, hmin⟩ := I.exists_min_image
    (fun i => i.val * y.val + excess d s i.val) hI
  obtain ⟨hL, hU⟩ := (mem_filter.mp hx).2
  change L.val ≤ x.val at hL
  change x.val ≤ U.val at hU
  refine ⟨x, hL, hU, ?_, ?_⟩
  · by_cases he : x = L
    · exact Or.inl he
    right
    have hne : x.val ≠ L.val := fun h => he (Fin.ext h)
    change y.val ≤ rankCount d s x.val
    let a : Grade n := ⟨x.val - 1, by omega⟩
    have ha : a.val + 1 = x.val := by dsimp [a]; omega
    have cmp := hmin a (mem_filter.mpr ⟨mem_univ _, by
      change L.val ≤ a.val ∧ a.val ≤ U.val
      omega⟩)
    have step := excess_rank_step d s a.val
    rw [← ha, Nat.succ_mul] at cmp
    rw [← ha]
    omega
  · by_cases he : x = U
    · exact Or.inl he
    right
    have hne : x.val ≠ U.val := fun h => he (Fin.ext h)
    change rankCount d s (x.val + 1) ≤ y.val
    let b : Grade n := ⟨x.val + 1, by omega⟩
    have hb : b.val = x.val + 1 := rfl
    have cmp := hmin b (mem_filter.mpr ⟨mem_univ _, by
      change L.val ≤ b.val ∧ b.val ≤ U.val
      omega⟩)
    have step := excess_rank_step d s x.val
    rw [hb, Nat.succ_mul] at cmp
    omega

/-- Rank counts decrease with the grade, so the two tests imply optimality
against every grade in the block. -/
theorem peak_le {d : Fin n → ℕ} {s : Finset (Fin n)} {L U x y z : Grade n}
    (hp : Peak L U x y (s.filter fun v => x.val ≤ d v).card
      (s.filter fun v => x.val < d v).card) (hl : L ≤ z) (hu : z ≤ U) :
    x.val * y.val + excess d s x.val ≤ z.val * y.val + excess d s z.val := by
  rcases lt_trichotomy x.val z.val with h | h | h
  · have hy : rankCount d s (x.val + 1) ≤ y.val := hp.2.resolve_left
      (ne_of_lt (lt_of_lt_of_le (Fin.lt_def.mpr h) hu))
    suffices ∀ j : ℕ, x.val ≤ j →
        x.val * y.val + excess d s x.val ≤ j * y.val + excess d s j from this _ h.le
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have hmono := rankCount_antitone d s (show x.val + 1 ≤ j + 1 from Nat.succ_le_succ hj)
      have step := excess_rank_step d s j
      rw [Nat.succ_mul]
      omega
  · rw [h]
  · have hy : y.val ≤ rankCount d s x.val := hp.1.resolve_left
      (ne_of_gt (lt_of_le_of_lt hl (Fin.lt_def.mpr h)))
    suffices ∀ j : ℕ, j ≤ x.val →
        x.val * y.val + excess d s x.val ≤ j * y.val + excess d s j from this _ h.le
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      have hmono := rankCount_antitone d s (show j + 1 ≤ x.val from hj)
      have step := excess_rank_step d s j
      rw [Nat.succ_mul] at ih
      omega

end BDR.Sharp
