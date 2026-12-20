import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import BDR.GridRanks
import Mathlib.Order.Interval.Finset.Nat

/-!
# Choosing nested intervals on all layers

At each descent a test rules out a small number of children. Give
each test weight one initially and multiply its weight by 2^196
whenever the chosen child fails the test. A child exists for which
the sum of the weights at most doubles. After 12T steps this controls
all tests at once, including those tracing a moving layer.
-/

open Finset

namespace BDR.Sharp

variable {A F : ℕ} {α σ : Type} [Fintype α]

private theorem weight_average (hf : 12*F ≤ A) (p : Fin A → Prop) [DecidablePred p]
    (small : (univ.filter p).card ≤ 12) :
    (∑ j, if p j then F else 1) ≤ 2 * A := by
  rw [sum_ite, sum_const, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, mul_one]
  have hp := (Nat.mul_le_mul_right F small).trans hf
  have hn := card_filter_le univ (fun k => ¬ p k)
  rw [card_univ, Fintype.card_fin] at hn
  rw [two_mul]
  exact Nat.add_le_add hp hn

private theorem child_of_weight (ha : 0 < A) (hf : 12*F ≤ A) (w : α → ℕ)
    (p : α → Fin A → Prop) [∀ i, DecidablePred (p i)]
    (small : ∀ i, (univ.filter (p i)).card ≤ 12) :
    ∃ j, (∑ i, w i * (if p i j then F else 1)) ≤ 2 * ∑ i, w i := by
  have bound : (∑ j, ∑ i, w i * (if p i j then F else 1)) ≤
      ∑ _ : Fin A, 2 * ∑ i, w i := by
    rw [sum_comm, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
      ← mul_assoc, mul_comm A, mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_sum, mul_comm (2*A)]
    exact Nat.mul_le_mul_left _ (weight_average hf _ (small i))
  obtain ⟨j, _, hj⟩ := exists_le_of_sum_le (show (@univ (Fin A) _).Nonempty from
    ⟨⟨0, ha⟩, mem_univ _⟩) bound
  exact ⟨j, hj⟩

/-- Choose the children from the root downwards. The tests may depend
on the current interval, hence on all previous choices. -/
private theorem adaptive_chain (ha : 0 < A) (hf : 12*F ≤ A)
    (step : ℕ → σ → Fin A → σ) (bad : α → ℕ → σ → Fin A → Prop)
    [∀ i s I, DecidablePred (bad i s I)]
    (small : ∀ i s I, (univ.filter (bad i s I)).card ≤ 12)
    (L : ℕ) (top : σ) (w : α → ℕ) :
    ∃ (I : ℕ → σ) (pick : ℕ → Fin A), I L = top ∧
      (∀ s, 0 < s → s ≤ L → I (s-1) = step s (I s) (pick s)) ∧
      ∀ i, w i * F ^ ((Icc 1 L).filter (fun s => bad i s (I s) (pick s))).card ≤
        2^L * ∑ k, w k := by
  induction L generalizing top w with
  | zero =>
    refine ⟨fun _ => top, fun _ => ⟨0, ha⟩, rfl, by omega, ?_⟩
    intro i
    have h : Icc 1 0 = (∅ : Finset ℕ) := by ext; simp
    simp only [h, filter_empty, card_empty, pow_zero, mul_one, one_mul]
    exact single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
  | succ L ih =>
    obtain ⟨j, hj⟩ := child_of_weight ha hf w (fun i => bad i (L+1) top)
      (fun i => small i _ _)
    let w' (i) := w i * (if bad i (L+1) top j then F else 1)
    obtain ⟨I, pick, root, descent, bound⟩ := ih (step (L+1) top j) w'
    let J (s : ℕ) := if s = L+1 then top else I s
    let take (s : ℕ) := if s = L+1 then j else pick s
    refine ⟨J, take, by simp [J], ?_, ?_⟩
    · intro s hs hs'
      rcases hs'.eq_or_lt with rfl | h
      · simpa [J, take] using root
      · simpa [J, take, h.ne, show s-1 ≠ L+1 by omega] using descent s hs (by omega)
    intro i
    have hbound : w' i * F ^ ((Icc 1 L).filter (fun s => bad i s (I s) (pick s))).card ≤
        2^(L+1) * ∑ k, w k := by
      rw [pow_succ, mul_assoc (2^L)]
      exact (bound i).trans (Nat.mul_le_mul_left _ hj)
    have hcc : Icc 1 (L+1) = insert (L+1) (Icc 1 L) := by
      ext z
      simp only [mem_insert, mem_Icc]
      omega
    have he : (Icc 1 L).filter (fun s => bad i s (J s) (take s)) =
        (Icc 1 L).filter (fun s => bad i s (I s) (pick s)) := by
      apply filter_congr
      intro s hs
      have h := (mem_Icc.mp hs).2
      simp [J, take, show s ≠ L+1 by omega]
    have hn : L+1 ∉ (Icc 1 L).filter (fun s => bad i s (I s) (pick s)) := by simp
    rw [hcc, filter_insert, he, show J (L+1) = top by simp [J], show take (L+1) = j by simp [take]]
    by_cases h : bad i (L+1) top j
    · rw [if_pos h, card_insert_of_notMem hn, pow_succ, mul_comm _ F, ← mul_assoc]
      simpa only [w', if_pos h] using hbound
    · rw [if_neg h]
      simpa only [w', if_neg h, mul_one] using hbound

/-- Encode a moving layer by its initial row and a ternary word. -/
private def traceRow {r : ℕ} (i : ℕ) (word : Fin r → Fin 3) : ℕ → ℕ
  | 0 => i
  | s+1 => if h : s < r then traceRow i word s + (word ⟨s,h⟩).val - 1 else 0

private theorem trace_encoding (r : ℕ) (path : ℕ → ℕ)
    (moves : ∀ s, path s ≤ path (s+1)+1 ∧ path (s+1) ≤ path s+1) :
    ∃ word : Fin r → Fin 3, ∀ s, s ≤ r → traceRow (path 0) word s = path s := by
  let word (k : Fin r) : Fin 3 :=
    ⟨path (k.val+1) + 1 - path k.val, by have := moves k.val; omega⟩
  refine ⟨word, ?_⟩
  intro s hs
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [traceRow, dif_pos (show s < r from hs), ih (by omega)]
    dsimp [word]
    have := moves s
    omega

private abbrev Trial (T : ℕ) := Fin (T^5) × ((Fin (12*T) → Fin 3) ⊕ Fin (T^3+2))

private theorem trial_bound {T : ℕ} (hT : 1 ≤ T) :
    2^(12*T) * Fintype.card (Trial T) ≤ 2^(43*T) := by
  simp only [Trial, Fintype.card_prod, Fintype.card_sum, Fintype.card_fun, Fintype.card_fin]
  have t : T ≤ 2^T := Nat.lt_two_pow_self.le
  have h₁ : T^5 ≤ 2^(5*T) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left t _
  have h₂ : 3^(12*T) ≤ 2^(24*T) := by
    rw [show 24*T = 2*(12*T) by omega, pow_mul 2]
    exact Nat.pow_le_pow_left (show 3 ≤ 2^2 by decide) _
  have h₃ : T^3 + 2 ≤ 2^(24*T) := by
    have ha : T^3 ≤ 2^(24*T - 1) := by
      apply (Nat.pow_le_pow_left t 3).trans
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hb : 2 ≤ 2^(24*T - 1) := by
      exact Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
    have hc : 2^(24*T) = 2^(24*T - 1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  have h₄ : 3^(12*T) + (T^3+2) ≤ 2^(24*T+1) := by rw [pow_succ 2]; omega
  calc
    _ ≤ 2^(12*T) * (2^(5*T) * 2^(24*T+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁ h₄)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

private def trialFails {T : ℕ} (P : ℕ → Fin A → ℕ) (a : Trial T) (s : ℕ) (j : Fin A) : Prop :=
  match a.2 with
  | .inl word => RankBad P (T^5) (traceRow a.1.val word s) j
  | .inr k => Isolated P a.1.val (2^k.val) j

private instance {T : ℕ} (P : ℕ → Fin A → ℕ) (a : Trial T) (s : ℕ) (j : Fin A) :
    Decidable (trialFails P a s j) := by
  rcases a with ⟨i, word | k⟩ <;> simp only [trialFails] <;> infer_instance

private theorem trialFails_bound {T : ℕ} (P : ℕ → Fin A → ℕ) (a : Trial T) (s : ℕ) :
    (univ.filter (trialFails P a s)).card ≤ 12 := by
  rcases a with ⟨i, word | k⟩
  · exact rankBad_bound P (T^5) (traceRow i.val word s)
  · exact (isolated_bound P i.val (2^k.val)).trans (by decide)

private theorem count_trials {T : ℕ} (hT : 1 ≤ T) (step : ℕ → σ → Fin (2^200) → σ)
    (P : ℕ → σ → ℕ) (top : σ) :
    ∃ (I : ℕ → σ) (pick : ℕ → Fin (2^200)), I (12*T) = top ∧
      (∀ s, 0 < s → s ≤ 12*T → I (s-1) = step s (I s) (pick s)) ∧
      ∀ a : Trial T, ((Icc 1 (12*T)).filter (fun s =>
        trialFails (fun i j => P i (step s (I s) j)) a s (pick s))).card ≤ T/4 := by
  let bad (a : Trial T) (s : ℕ) (I : σ) := trialFails (fun i j => P i (step s I j)) a s
  have small (a s I) : (univ.filter (bad a s I)).card ≤ 12 :=
    trialFails_bound (fun i j => P i (step s I j)) a s
  obtain ⟨I, pick, root, descent, bound⟩ :=
    adaptive_chain (show 0 < 2^200 by decide) (show 12*2^196 ≤ 2^200 by decide)
      step bad small (12*T) top (fun _ => 1)
  refine ⟨I, pick, root, descent, ?_⟩
  intro a
  have h := bound a
  rw [one_mul, sum_const, card_univ, Nat.nsmul_eq_mul, mul_one, ← pow_mul] at h
  have ht := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp (h.trans (trial_bound hT))
  unfold bad at ht
  omega

/-- For every scale on an interval tree, there is a chain satisfying both
exception bounds simultaneously. The interval at level zero is a leaf.
Each chosen index belongs to its parent level, from 1 to 12T. -/
theorem choose_nested {T : ℕ} (hT : 1 ≤ T) (top : σ)
    (step : ℕ → σ → Fin (2^200) → σ) (P : ℕ → σ → ℕ) :
    ∃ (I : ℕ → σ) (pick : ℕ → Fin (2^200)), I (12*T) = top ∧
      (∀ s, 0 < s → s ≤ 12*T → I (s-1) = step s (I s) (pick s)) ∧
      (∀ path : ℕ → ℕ, (∀ s, path s < T^5) →
        (∀ s, path s ≤ path (s+1)+1 ∧ path (s+1) ≤ path s+1) →
        ((Icc 1 (12*T)).filter (fun s =>
          RankBad (fun i j => P i (step s (I s) j)) (T^5) (path s) (pick s))).card ≤ T/4) ∧
      (∀ i k, i < T^5 → k ≤ T^3+1 →
        ((Icc 1 (12*T)).filter (fun s =>
          Isolated (fun i j => P i (step s (I s) j)) i (2^k) (pick s))).card ≤ T/4) := by
  obtain ⟨I, pick, root, descent, bound⟩ := count_trials hT step P top
  refine ⟨I, pick, root, descent, ?_, ?_⟩
  · intro path rows moves
    obtain ⟨word, enc⟩ := trace_encoding (12*T) path moves
    apply le_trans _ (bound (⟨path 0, rows 0⟩, .inl word))
    apply card_le_card
    intro s hs
    obtain ⟨hs, hb⟩ := mem_filter.mp hs
    apply mem_filter.mpr
    refine ⟨hs, ?_⟩
    simp only [trialFails, enc s (mem_Icc.mp hs).2]
    exact hb
  · intro i k hi hk
    apply le_trans _ (bound (⟨i,hi⟩, .inr ⟨k, Nat.lt_succ_of_le hk⟩))
    apply card_le_card
    intro s hs
    exact mem_filter.mpr (mem_filter.mp hs)

end BDR.Sharp
