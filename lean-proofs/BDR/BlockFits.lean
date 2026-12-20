import BDR.BlockComplete
import BDR.RangeWidth
import BDR.Contracted
import BDR.SharpBudget
import BDR.TableBound
import BDR.Canonical

/-!
# Width of the witness for the block tests

An anchor on each vertical run of the greedy path survives contraction
to blocks. It lets us extend the decomposition of the contact graph to
all the tests in the target intervals. If a single bag already fits the
budget, only validity of the labels is needed.
-/

namespace BDR.Sharp

/-- The full set of blocks fits in one bag. -/
theorem block_fits_full {n m : ℕ} {d : Fin n → ℕ} {s : Finset (Fin n)}
    {b : Grade n → Grade m} {l u : Grade m → Grade n} {M : ℤ}
    (hd : ∀ v, d v < n) (hm : Exchange.Maximizing n M (s.val.map d) (sᶜ.val.map d))
    (ms : m ≤ n) (hb : Monotone b) (onto : Function.Surjective b)
    (hf : ∀ i y, b y = i ↔ l i ≤ y ∧ y ≤ u i)
    (listed : ∀ i, Listed d (vertices d (l i) (u i)) (s ∩ vertices d (l i) (u i))) :
    (blockTests d m).Fits n := by
  obtain ⟨hs, rows⟩ := hm.toRows
  obtain ⟨c, hc, anti, _⟩ := anchored_ranks_of_rows hd hs rows
  obtain ⟨f, valid, _⟩ := block_complete hd hc anti hb onto hf listed
  exact ⟨f, valid, (one_bag _).weaken ms⟩

/-- Without a large family of tracks, the chosen labels have a
witness of width bounded by the search capacity. -/
theorem block_fits {C n m : ℕ} {d : Fin n → ℕ} {s : Finset (Fin n)} {t : Grade n}
    {b : Grade n → Grade m} {l u : Grade m → Grade n} {M : ℤ}
    (hd : ∀ v, d v < n) (hm : Exchange.Maximizing n M (s.val.map d) (sᶜ.val.map d))
    (ms : m ≤ n) (hb : Monotone b) (onto : Function.Surjective b)
    (hf : ∀ i y, b y = i ↔ l i ≤ y ∧ y ≤ u i)
    (listed : ∀ i, Listed d (vertices d (l i) (u i)) (s ∩ vertices d (l i) (u i)))
    (sep : ∀ i j : Grade n, GreedyContact n (rankSlack d s) i.val j.val →
      min i j ≤ t ∧ t ≤ max i j)
    (noTracks : Layout.Tracks (blockX b) (blockY b) (@Layout.Turn.tag n (rankSlack d s) t)
      (H C n) (4*(q C n+2)) → False) :
    (blockTests d m).Fits (capacity C n) := by
  unfold capacity
  rcases le_total n (4 * (width C n + 1) - 1) with small | large
  · rw [min_eq_left small]
    exact block_fits_full hd hm ms hb onto hf listed
  rw [min_eq_right large]
  obtain ⟨hs, rows⟩ := hm.toRows
  obtain ⟨c, hc, anti, anchor⟩ := anchored_ranks_of_rows hd hs rows
  obtain ⟨f, valid, ends⟩ := block_complete hd hc anti hb onto hf listed
  have height : 2 ≤ H C n := by unfold H; omega
  obtain ⟨G, hw, pub, edge⟩ := contracted_contact_width hb onto sep height noTracks
  refine ⟨f, valid, range_width hw b c l u hb onto anti hf pub ?_ ?_⟩
  · intro y
    obtain ⟨a, ha, he, contact⟩ := anchor y
    refine ⟨a, ha, he, ?_⟩
    rw [← he]
    exact edge _ _ contact
  · intro i j hij
    rw [Tests.witness, SimpleGraph.fromRel_adj] at hij
    have direct (x y : Grade m) (h : (blockTests d m).needs x (f x) y) (hne : x ≠ y) :
        G.Adj x y ∨ (b (c (u x)) ≤ y ∧ y ≤ b (c (l x))) := by
      rcases h with eq | forward | back | ask
      · exact (hne eq).elim
      · exact Or.inl (pub _ _ forward)
      · exact Or.inl (pub _ _ back).symm
      · simp only [blockTests, decide_eq_true_eq, (ends x).1, (ends x).2] at ask
        exact Or.inr ask
    rcases hij.2 with h | h
    · exact (direct i j h hij.1).imp_right Or.inl
    · exact (direct j i h hij.1.symm).imp SimpleGraph.Adj.symm Or.inr

end BDR.Sharp
