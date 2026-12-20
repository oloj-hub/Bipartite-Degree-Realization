import BDR.BlockTests
import BDR.BlockPartition

/-!
An antitone choice of cutoffs sends every rank in a block between the
cutoffs of its endpoints. Thus every local minimum tested in the target
interval is at least as good as the original cutoff for that rank.
-/

open Finset

namespace BDR.Sharp

theorem block_complete {n m : ℕ} {d : Fin n → ℕ} {s : Finset (Fin n)}
    {c : Grade n → Grade n} {b : Grade n → Grade m} {l u : Grade m → Grade n}
    (hd : ∀ v, d v < n) (hc : Ranks d s c) (anti : Antitone c)
    (hb : Monotone b) (onto : Function.Surjective b)
    (hf : ∀ i y, b y = i ↔ l i ≤ y ∧ y ≤ u i)
    (listed : ∀ i, Listed d (vertices d (l i) (u i)) (s ∩ vertices d (l i) (u i))) :
    ∃ f : Grade m → BLabel d m, (blockTests d m).Valid f ∧
      ∀ i, (f i).val.p = b (c (u i)) ∧ (f i).val.q = b (c (l i)) := by
  obtain ⟨ord, first, last, adj⟩ := block_boundaries b l u hb onto hf
  obtain ⟨bounds, hz, links, matches'⟩ := profiles_complete hd hf ord last adj s
  let f : Grade m → BLabel d m := fun i =>
    ⟨⟨l i, u i, s ∩ vertices d (l i) (u i),
      ⟨(s.filter fun v => (u i).val < d v).card, Nat.lt_succ_of_le (bounds i).1⟩,
      ⟨excess d s (u i).val, Nat.lt_succ_of_le (bounds i).2⟩,
      b (c (u i)), b (c (l i)), l (b (c (u i))), u (b (c (l i)))⟩, listed i⟩
  refine ⟨f, ?_, fun _ => ⟨rfl, rfl⟩⟩
  intro i j _
  simp only [blockTests, decide_eq_true_eq, f]
  have left := ((hf _ (c (u i))).mp rfl).1
  have right := ((hf _ (c (l i))).mp rfl).2
  have hcut := anti (ord i)
  refine ⟨ord i, hb hcut, left.trans (hcut.trans right), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    refine ⟨first, ?_⟩
    have hzero := (hf 0 0).mpr ⟨first.le, Fin.zero_le _⟩
    rw [(matches' 0 0 hzero).2.2, ← sum_add_sum_compl s d, ← hc.1, two_mul]
    simp [excess]
  · rintro rfl
    exact ⟨last, hz⟩
  · intro hij
    exact ⟨adj i j hij, links i j hij⟩
  · intro hj
    exact congrArg l hj.symm
  · intro hj
    exact congrArg u hj.symm
  · intro _ _ y x hly huy hlx hux hp
    have hx := matches' j x ((hf j x).mpr ⟨hlx, hux⟩)
    have hy := matches' i y ((hf i y).mpr ⟨hly, huy⟩)
    rw [hx.2.1, hx.1] at hp
    rw [hx.2.2, hy.2.2, block_row_iff hc.1]
    have hmin := peak_le hp (left.trans (anti huy)) ((anti hly).trans right)
    exact (Nat.add_le_add_right hmin _).trans (hc.2 y)

end BDR.Sharp
