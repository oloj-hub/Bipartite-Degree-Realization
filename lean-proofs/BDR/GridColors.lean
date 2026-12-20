import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# A common coloring for the chosen heights

We count ordered pairs of equally colored elements, including the
diagonal. On a set of size s the average number of pairs is at most
2s. If fewer than s/4 colors occur there are more than 3s pairs,
and even a set with all colors contributes s. Averaging over the
representatives gives a single coloring that works for at least half.
-/

open Finset

namespace BDR.Sharp.Ordering

variable {β : Type} [Fintype β] [DecidableEq β] {s : ℕ}

/-- Recolor x arbitrarily. The old color is recoverable at y. -/
private theorem pair_count {x y : β} (hne : y ≠ x) :
    (∑ c : β → Fin s, if c y = c x then 1 else 0) * s ≤ Fintype.card (β → Fin s) := by
  let C := univ.filter (fun c : β → Fin s => c y = c x)
  let recolor (p : C × Fin s) : β → Fin s := Function.update p.1.val x p.2
  have inj : Function.Injective recolor := by
    rintro ⟨⟨c, hc⟩, a⟩ ⟨⟨d, hd⟩, b⟩ h
    change Function.update c x a = Function.update d x b at h
    have at_other (z) (hz : z ≠ x) : c z = d z := by
      simpa only [Function.update_of_ne hz] using congrFun h z
    apply Prod.ext
    · apply Subtype.ext
      funext z
      by_cases hz : z = x
      · subst z
        exact (mem_filter.mp hc).2.symm.trans ((at_other y hne).trans (mem_filter.mp hd).2)
      · exact at_other z hz
    · simpa only [Function.update_self] using congrFun h x
  have card := Fintype.card_le_of_injective recolor inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at card
  rw [← card_filter]
  exact card

private def pairs (B : Finset β) (c : β → Fin s) : ℕ :=
  ∑ x ∈ B, (B.filter fun y => c y = c x).card

private theorem average_pairs (hs : 0 < s) (B : Finset β) (hb : B.card = s) :
    (∑ c : β → Fin s, pairs B c) ≤ ∑ _ : β → Fin s, 2*s := by
  let N := Fintype.card (β → Fin s)
  have bound (x : β) (hx : x ∈ B) :
      (∑ c : β → Fin s, (B.filter fun y => c y = c x).card) ≤ 2*N := by
    let Q (y : β) := ∑ c : β → Fin s, if c y = c x then 1 else 0
    have off : (∑ y ∈ B.erase x, Q y) ≤ N := by
      apply Nat.le_of_mul_le_mul_right _ hs
      rw [sum_mul, Nat.mul_comm N]
      calc
        _ ≤ ∑ _ ∈ B.erase x, N := sum_le_sum fun _ hy => pair_count (mem_erase.mp hy).1
        _ = (B.erase x).card * N := by rw [sum_const, Nat.nsmul_eq_mul]
        _ ≤ s*N := Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans hb.le)
    simp only [card_filter]
    rw [sum_comm]
    change (∑ y ∈ B, Q y) ≤ 2*N
    have diag : Q x = N := by simp [Q, N]
    rw [← sum_erase_add _ _ hx, diag]
    omega
  unfold pairs
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ B, 2*N := sum_le_sum bound
    _ = _ := by
      simp only [sum_const, card_univ, Nat.nsmul_eq_mul, hb, N]
      ac_rfl

private theorem four_mul_le (a : ℕ) : 4*a ≤ a*a + 4 := by
  by_cases h : 4 ≤ a
  · exact le_trans (Nat.mul_le_mul_right a h) (Nat.le_add_right _ _)
  · have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide

omit [Fintype β] [DecidableEq β] in
private theorem pairs_lower (B : Finset β) (hb : B.card = s) (c : β → Fin s) :
    3*s ≤ pairs B c + (if s ≤ 4*(B.image c).card then 2*s else 0) := by
  split
  · have base : B.card ≤ pairs B c := by
      unfold pairs
      calc
        _ = ∑ _ ∈ B, 1 := by simp
        _ ≤ ∑ x ∈ B, (B.filter fun y => c y = c x).card := by
          refine sum_le_sum fun x hx => ?_
          exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
    omega
  · let m (z : Fin s) := (B.filter (fun y => c y = z)).card
    have total : (∑ z ∈ B.image c, m z) = s :=
      (card_eq_sum_card_fiberwise (f := c) (s := B) (t := B.image c)
        (fun _ h => mem_image_of_mem _ h)).symm.trans hb
    have eq : pairs B c = ∑ z ∈ B.image c, m z * m z := by
      simpa only [pairs, m, Nat.nsmul_eq_mul] using sum_comp (s := B) m c
    have h : (∑ z ∈ B.image c, 4*m z) ≤ ∑ z ∈ B.image c, (m z * m z + 4) :=
      sum_le_sum (fun z _ => four_mul_le _)
    rw [← mul_sum, total, sum_add_distrib, ← eq, sum_const, Nat.nsmul_eq_mul] at h
    omega

/-- A common coloring leaves a quarter of the colors visible in at least
half the sets. The number of colors must be positive. -/
theorem coloring (hs : 0 < s) (S : Finset ℕ) (A : ℕ → Finset β)
    (hA : ∀ r ∈ S, s ≤ (A r).card) :
    ∃ (c : β → Fin s) (U : Finset ℕ), U ⊆ S ∧ S.card ≤ 2 * U.card ∧
      ∀ r ∈ U, s ≤ 4 * ((A r).image c).card := by
  have sub (r : ℕ) : ∃ B : Finset β, r ∈ S → B ⊆ A r ∧ B.card = s := by
    by_cases hr : r ∈ S
    · obtain ⟨B, hsub, hb⟩ := exists_subset_card_eq (hA r hr)
      exact ⟨B, fun _ => ⟨hsub, hb⟩⟩
    · exact ⟨∅, fun h => (hr h).elim⟩
  choose B hB using sub
  have avg : (∑ c : β → Fin s, ∑ r ∈ S, pairs (B r) c) ≤
      ∑ _ : β → Fin s, ∑ _ ∈ S, 2*s := by
    rw [sum_comm, sum_comm (s := univ)]
    exact sum_le_sum (fun r hr => average_pairs hs _ (hB r hr).2)
  have nonempty : (univ : Finset (β → Fin s)).Nonempty :=
    ⟨fun _ => ⟨0,hs⟩, mem_univ _⟩
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le nonempty avg
  let keep (r : ℕ) := s ≤ 4*((B r).image c).card
  let U := S.filter keep
  refine ⟨c, U, filter_subset _ _, ?_, ?_⟩
  · have lower : (∑ _ ∈ S, 3*s) ≤
        ∑ r ∈ S, (pairs (B r) c + (if keep r then 2*s else 0)) :=
      sum_le_sum (fun r hr => pairs_lower _ (hB r hr).2 c)
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.nsmul_eq_mul,
      Nat.nsmul_eq_mul] at lower
    rw [sum_const, Nat.nsmul_eq_mul] at hc
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.mul_assoc]
    rw [← Nat.mul_assoc, Nat.mul_comm S.card 3, Nat.mul_assoc, ← Nat.mul_assoc U.card,
      Nat.mul_comm U.card 2, Nat.mul_assoc] at lower
    rw [← Nat.mul_assoc, Nat.mul_comm S.card 2, Nat.mul_assoc] at hc
    omega
  · intro r hr
    obtain ⟨hs, hk⟩ := mem_filter.mp hr
    exact le_trans hk
      (Nat.mul_le_mul_left _ (card_le_card (image_subset_image (hB r hs).1)))

end BDR.Sharp.Ordering
