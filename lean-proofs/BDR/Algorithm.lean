import BDR.Certificate
import BDR.Instrument
import BDR.Precompute
import BDR.PreparationCost

/-!
# Decision algorithm

We first inspect all degrees. A simple graph cannot realize a degree
of at least n. The remaining work is the counted table search. We cap
the width by n since one bag suffices at this width.

The result consists of the decision bit and the number of visits to
input positions, code slots, grade predicates, table entries, candidate
updates and the ordered pairs tested inside each update.
-/

namespace BDR

variable {n : ℕ} {d : Fin n → ℕ}

def capacity (n : ℕ) : ℕ := min n (2 * (width n + 1) - 1)

def decideBDR (d : Fin n → ℕ) : Bool × ℕ :=
  let invalid := Finset.univ.filter fun v => n ≤ d v
  if invalid = ∅ then
    let prepared := prepare d
    let search := prepared.1.runCounted (capacity n)
    (search.1, n + prepared.2 + search.2)
  else (false, n)

theorem one_bag (G : SimpleGraph (Grade n)) : HasPathwidthAtMost G n := by
  refine ⟨1,fun _ => Finset.univ, ⟨fun _ => ⟨0,Finset.mem_univ _⟩, ?_, ?_⟩, ?_⟩
  · exact fun _ _ _ => ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩
  · exact fun _ _ _ _ _ _ _ _ => Finset.mem_univ _
  · intro i
    simp [Grade]

theorem fits_capacity (h : Realizable d) : (tests d).Fits (capacity n) := by
  unfold capacity
  rcases le_total n (2 * (width n + 1) - 1) with small | large
  · rw [min_eq_left small]
    obtain ⟨s,c,hc⟩ := ranks_of_realizable h
    exact fits_of_ranks h.degree_lt hc (one_bag _)
  · rw [min_eq_right large]
    have hn : 2 ≤ n := by unfold width at large; omega
    obtain ⟨s,c,hc,hw⟩ := bounded_certificate hn h
    exact fits_of_ranks h.degree_lt hc hw

private theorem input_check (d : Fin n → ℕ) :
    (Finset.univ.filter fun v => n ≤ d v) = ∅ ↔ ∀ v, d v < n := by
  simp [Finset.filter_eq_empty_iff]

theorem decideBDR_correct (d : Fin n → ℕ) : (decideBDR d).1 = true ↔ Realizable d := by
  unfold decideBDR
  dsimp only
  split
  · rename_i ok
    rw [prepare_eq, Tests.runCounted_fst]
    constructor
    · intro yes
      obtain ⟨f,hf⟩ := (tests d).valid_of_run yes
      obtain ⟨s,hs⟩ := valid_ranks ((input_check d).mp ok) hf
      exact hs.realizable
    · exact fun h => (tests d).run_of_fits (fits_capacity h)
  · rename_i bad
    exact iff_of_false Bool.false_ne_true (fun h => bad ((input_check d).mpr h.degree_lt))

theorem decideBDR_visits (d : Fin n → ℕ) (hn : 2 ≤ n) :
    (decideBDR d).2 ≤
      n + (n+1)*n + Fintype.card (Entry.Code n (Label n) (capacity n)) *
        Entry.decodeWork n (capacity n) + (tests d).tableWork (capacity n) := by
  unfold decideBDR
  rw [prepare_eq]
  dsimp only
  split
  · rw [Nat.add_assoc (n + (n+1)*n)]
    exact Nat.add_le_add_left ((tests d).runCounted_le (capacity n) (by omega)) _
  · exact le_trans (Nat.le_add_right n _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private theorem add_budget {m a b : ℕ} (hm : 0 < m)
    (ha : a ≤ 2 ^ (2 ^ (100 * m))) (hb : b ≤ 2 ^ (2 ^ (110 * m))) :
    a + b ≤ 2 ^ (2 ^ (111 * m)) := by
  have hv : 100 * m ≤ 110 * m := by omega
  have hw : 110 * m < 111 * m := by omega
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hv
  have h₂ := Nat.pow_lt_pow_right (by decide : 1 < 2) hw
  have h₃ := Nat.add_le_add (ha.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h₁)) hb
  rw [← Nat.mul_two, ← Nat.pow_succ] at h₃
  exact h₃.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt h₂))

theorem decideBDR_cost (d : Fin n → ℕ) (hn : 2 ≤ n) :
    (decideBDR d).2 ≤ 2 ^ (2 ^ (111 * scale n)) := by
  have hk : capacity n ≤ 2 * (width n + 1) - 1 := min_le_right _ _
  have hc : capacity n ≤ n := min_le_left _ _
  have h₁ := preparation_bound (Label n) hn hc hk (label_card_le n hn)
  have h₂ := (tests d).tableWork_le (capacity n) hn hk (label_card_le n hn)
  exact (decideBDR_visits d hn).trans (add_budget (scale_pos n) h₁ h₂)

end BDR
