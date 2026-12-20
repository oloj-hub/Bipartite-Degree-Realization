import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bounded subsequence whose sum is divisible by a prescribed integer -/

namespace BDR.Sharp
open Finset

private theorem multiple_group {n K : ℕ} (a : Fin n → ℕ) {R : Finset (Fin n)}
    (hk : 0 < K) (enough : K ≤ R.card) :
    ∃ s ⊆ R, s.Nonempty ∧ s.card ≤ K ∧ K ∣ ∑ i ∈ s, a i := by
  obtain ⟨A, sub, size⟩ := exists_subset_card_eq enough
  let f := A.orderEmbOfFin size
  let pref (i : Fin (K+1)) := (univ.filter (fun j : Fin K => j.val < i.val)).image f
  let rem (i : Fin (K+1)) : Fin K := ⟨(∑ t ∈ pref i, a t) % K, Nat.mod_lt _ hk⟩
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt rem (by simp)
  have ordered : ∃ i j, i < j ∧ rem i = rem j := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨i, j, lt, eq⟩
    · exact ⟨j, i, gt, eq.symm⟩
  obtain ⟨i, j, lt, eq⟩ := ordered
  have le : pref i ⊆ pref j := by
    apply image_subset_image
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hx).2 lt⟩
  have inside : pref j ⊆ A := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    exact A.orderEmbOfFin_mem size t
  let t : Fin K := ⟨i.val, by omega⟩
  have hsub : pref j \ pref i ⊆ A := sdiff_subset.trans inside
  refine ⟨pref j \ pref i, hsub.trans sub, ⟨f t, mem_sdiff.mpr ⟨?_, ?_⟩⟩,
    (card_le_card hsub).trans_eq size, ?_⟩
  · exact mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _, lt⟩)
  · intro hx
    obtain ⟨u, hu, he⟩ := mem_image.mp hx
    have := (mem_filter.mp hu).2
    rw [f.injective he] at this
    exact (lt_irrefl i.val) this
  · have same : (∑ t ∈ pref i, a t) ≡ (∑ t ∈ pref j, a t) [MOD K] := congrArg Fin.val eq
    have h := (Nat.modEq_iff_dvd' (sum_le_sum_of_subset le)).mp same
    rwa [← sum_sdiff le, Nat.add_sub_cancel] at h

/-- Take a largest divisible selection below the threshold and add one
nonempty divisible group of at most K terms. -/
theorem sequence_multiple {n K r : ℕ} {a : Fin n → ℕ} {B X D₀ : ℝ}
    (hb : 64 ≤ B) (hr : (r : ℝ) ≤ B * D₀) (hr' : 0 < r) (hk : 0 < K)
    (hk' : (K : ℝ) ≤ 16 * B^2 * r) (hn : B^40 * D₀ ≤ (n : ℝ))
    (ha : ∀ i, 0 < a i ∧ (a i : ℝ) ≤ X) :
    ∃ s : Finset (Fin n), K ∣ ∑ i ∈ s, a i ∧
      (r : ℝ) * B^35 ≤ ((∑ i ∈ s, a i : ℕ) : ℝ) ∧
      ((∑ i ∈ s, a i : ℕ) : ℝ) ≤ (r : ℝ) * B^36 * X := by
  classical
  have hb1 : 1 ≤ B := by linarith
  have bp : 0 < B := by linarith
  have rp : 0 < (r : ℝ) := by exact_mod_cast hr'
  have dp : 0 < D₀ := pos_of_mul_pos_right (rp.trans_le hr) bp.le
  have room : (r : ℝ)*B^35 + K ≤ r*B^36 := by
    have p := pow_le_pow_right₀ hb1 (show 2 ≤ 35 by decide)
    calc
      _ ≤ r*B^35 + 16*B^35*r := add_le_add_right (hk'.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (by norm_num)) rp.le)) _
      _ = r*B^35 * 17 := by ring
      _ ≤ r*B^35 * B := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have space : (r : ℝ)*B^36 ≤ n := by
    calc
      _ ≤ B * D₀ * B^36 := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = B^37 * D₀ := by ring
      _ ≤ B^40 * D₀ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hb1 (by decide)) dp.le
      _ ≤ _ := hn
  let F := (univ : Finset (Fin n)).powerset.filter fun s =>
    K ∣ ∑ i ∈ s, a i ∧ ((∑ i ∈ s, a i : ℕ) : ℝ) < r*B^35
  have ne : F.Nonempty := ⟨∅, by simp [F]; positivity⟩
  obtain ⟨s, hs, best⟩ := F.exists_max_image card ne
  obtain ⟨dvd, low⟩ := (mem_filter.mp hs).2
  have size : s.card ≤ ∑ i ∈ s, a i := by
    simpa using sum_le_sum (s := s) (fun i _ => show 1 ≤ a i from (ha i).1)
  have old : (s.card : ℝ) < r*B^35 := (Nat.cast_le.mpr size).trans_lt low
  have avail : K ≤ (univ \ s).card := by
    have cap : (s.card : ℝ) + K ≤ (n : ℝ) := by linarith
    have cap' : s.card + K ≤ n := by exact_mod_cast cap
    simp [card_sdiff]
    omega
  obtain ⟨t, sub, ⟨j,hj⟩, small, dvd'⟩ := multiple_group a hk avail
  have dis : Disjoint s t := disjoint_left.mpr fun _ hi hi' => (mem_sdiff.mp (sub hi')).2 hi
  have div : K ∣ ∑ i ∈ s ∪ t, a i := by rw [sum_union dis]; exact dvd_add dvd dvd'
  refine ⟨s ∪ t, div, ?_, ?_⟩
  · by_contra! lt
    have hi := best _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), div, lt⟩)
    rw [card_union_of_disjoint dis] at hi
    have := card_pos.mpr (show t.Nonempty from ⟨j,hj⟩)
    omega
  · have cap : ((s ∪ t).card : ℝ) ≤ r*B^36 := by
      rw [card_union_of_disjoint dis, Nat.cast_add]
      exact (add_le_add old.le (Nat.cast_le.mpr small)).trans room
    rw [Nat.cast_sum]
    apply (sum_le_card_nsmul _ _ X (fun i _ => (ha i).2)).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right cap ((Nat.cast_nonneg _).trans (ha j).2)

end BDR.Sharp
