import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod

open Finset
namespace BDR

/-! Equal positive subset sums, with each entry indexed separately even
when the values coincide. We prove the stronger average criterion first. -/

section
variable {m n : ℕ}

private def prefixSet (m i : ℕ) : Finset (Fin m) :=
  univ.filter (fun k : Fin m => k.val < i)

private def prefSum (f : Fin m → ℕ) (i : ℕ) : ℕ :=
  ∑ k ∈ prefixSet m i, f k

private theorem prefix_subset {i j : ℕ} (h : i ≤ j) :
    prefixSet m i ⊆ prefixSet m j := by
  intro k hk
  simp [prefixSet] at hk ⊢
  exact lt_of_lt_of_le hk h

private theorem prefSum_end (f : Fin m → ℕ) : prefSum f m = ∑ k, f k := by
  have hu : prefixSet m m = univ := by
    ext k
    simp [prefixSet]
  unfold prefSum
  rw [hu]

private theorem prefSum_lt {f : Fin m → ℕ} (hf : ∀ k, 0 < f k)
    {i j : ℕ} (hij : i < j) (hj : j ≤ m) : prefSum f i < prefSum f j := by
  have hne : (prefixSet m j \ prefixSet m i).Nonempty := by
    refine ⟨⟨i, lt_of_lt_of_le hij hj⟩, ?_⟩
    simp [prefixSet, hij]
  have hp := sum_pos (f := f) (fun k _ => hf k) hne
  have hd := sum_sdiff (f := f) (prefix_subset (m := m) hij.le)
  unfold prefSum
  omega

private theorem prefSum_inj {f : Fin m → ℕ} (hf : ∀ k, 0 < f k)
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (h : prefSum f i = prefSum f j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((prefSum_lt hf hij hj).ne h).elim
  · exact hij
  · exact ((prefSum_lt hf hij hi).ne h.symm).elim

private theorem prefSum_difference {f : Fin m → ℕ} (hf : ∀ k, 0 < f k)
    {i j : ℕ} (hi : i ≤ m) (h : prefSum f i < prefSum f j) :
    ∃ A : Finset (Fin m), A.Nonempty ∧ ∑ k ∈ A, f k = prefSum f j - prefSum f i := by
  have hij : i ≤ j := by
    by_contra! hji
    exact (prefSum_lt hf hji hi).not_ge h.le
  have eq := sum_sdiff (f := f) (prefix_subset (m := m) hij)
  unfold prefSum at h ⊢
  refine ⟨prefixSet m j \ prefixSet m i, nonempty_of_sum_ne_zero (f := f) ?_, ?_⟩ <;> omega

/-- Representative of x - y modulo s for x,y < s. -/
private def residue (s x y : ℕ) : ℕ :=
  if y ≤ x then x - y else s + x - y

private theorem residue_lt {s x y : ℕ} (hx : x < s) (hy : y < s) :
    residue s x y < s := by
  unfold residue
  split <;> omega

private theorem residue_collision {s x y u v : ℕ}
    (hx : x < s) (hy : y < s) (hu : u < s) (hv : v < s) (hyv : y ≤ v)
    (he : residue s x y = residue s u v) :
    (x = u ∧ y = v) ∨ (y < v ∧
      ((x < u ∧ u - x = v - y) ∨ (u < x ∧ s - (x - u) = v - y))) := by
  unfold residue at he
  split at he <;> split at he <;> omega

/-- If the first list has the larger total, it suffices that its average
be strictly less than one plus the length of the other list. -/
theorem two_lists_equal_sum_of_larger_total (f : Fin m → ℕ) (g : Fin n → ℕ)
    (hf : ∀ i, 0 < f i) (hg : ∀ j, 0 < g j)
    (ht : (∑ j, g j) < ∑ i, f i) (hsize : (∑ i, f i) < m * (n + 1)) :
    ∃ A : Finset (Fin m), ∃ B : Finset (Fin n),
      A.Nonempty ∧ B.Nonempty ∧ ∑ i ∈ A, f i = ∑ j ∈ B, g j := by
  let s := ∑ k, f k
  have hF (i : Fin m) : prefSum f i.val < s := by
    simpa only [prefSum_end, s] using prefSum_lt hf i.isLt (le_refl m)
  have hG (j : Fin (n + 1)) : prefSum g j.val < s := by
    exact lt_of_le_of_lt (sum_le_sum_of_subset (subset_univ (prefixSet n j.val))) ht
  -- Use all proper prefixes of f and all prefixes, including the full one, of g.
  let diff : Fin m × Fin (n + 1) → Fin s :=
    fun p => ⟨residue s (prefSum f p.1.val) (prefSum g p.2.val),
      residue_lt (hF p.1) (hG p.2)⟩
  have hcard : Fintype.card (Fin s) < Fintype.card (Fin m × Fin (n + 1)) := by
    simpa only [Fintype.card_prod, Fintype.card_fin, s] using hsize
  obtain ⟨p, q, hpq, he⟩ := Fintype.exists_ne_map_eq_of_card_lt diff hcard
  have ordered (a b : Fin m × Fin (n + 1)) (hne : a ≠ b) (heq : diff a = diff b)
      (hord : prefSum g a.2.val ≤ prefSum g b.2.val) :
      ∃ A : Finset (Fin m), ∃ B : Finset (Fin n),
        A.Nonempty ∧ B.Nonempty ∧ ∑ i ∈ A, f i = ∑ j ∈ B, g j := by
    have ha : a.2.val ≤ n := Nat.le_of_lt_succ a.2.isLt
    have hb : b.2.val ≤ n := Nat.le_of_lt_succ b.2.isLt
    rcases residue_collision (hF a.1) (hG a.2) (hF b.1) (hG b.2) hord
        (congrArg Fin.val heq) with ⟨hx, hy⟩ | ⟨hy, hc⟩
    · exfalso
      apply hne
      exact Prod.ext (Fin.ext (prefSum_inj hf a.1.isLt.le b.1.isLt.le hx))
        (Fin.ext (prefSum_inj hg ha hb hy))
    obtain ⟨B, hB, eB⟩ := prefSum_difference hg ha hy
    rcases hc with ⟨hx, hexy⟩ | ⟨hx, hexy⟩
    · obtain ⟨A, hA, eA⟩ := prefSum_difference hf a.1.isLt.le hx
      exact ⟨A, B, hA, hB, eA.trans (hexy.trans eB.symm)⟩
    · -- The cyclic interval in f crosses its end. Take the complement.
      obtain ⟨A, _, eA⟩ := prefSum_difference hf b.1.isLt.le hx
      have hs : (∑ k ∈ A, f k) + (∑ k ∈ Aᶜ, f k) = s := sum_add_sum_compl A f
      have he' : (∑ k ∈ Aᶜ, f k) = ∑ j ∈ B, g j := by omega
      have hn : (∑ k ∈ Aᶜ, f k) ≠ 0 := by omega
      exact ⟨Aᶜ, B, nonempty_of_sum_ne_zero hn, hB, he'⟩
  rcases le_total (prefSum g p.2.val) (prefSum g q.2.val) with h | h
  · exact ordered p q hpq he h
  · exact ordered q p hpq.symm he.symm h

/-- Appendix H, average test, stated without division. Each average
is at most the length of the other list. -/
theorem two_lists_equal_sum_of_averages (f : Fin m → ℕ) (g : Fin n → ℕ)
    (hm : 0 < m) (hn : 0 < n)
    (hf : ∀ i, 0 < f i) (hg : ∀ j, 0 < g j)
    (hF : (∑ i, f i) ≤ m * n) (hG : (∑ j, g j) ≤ n * m) :
    ∃ A : Finset (Fin m), ∃ B : Finset (Fin n),
      A.Nonempty ∧ B.Nonempty ∧ ∑ i ∈ A, f i = ∑ j ∈ B, g j := by
  rcases lt_trichotomy (∑ j, g j) (∑ i, f i) with ht | ht | ht
  · exact two_lists_equal_sum_of_larger_total f g hf hg ht
      (lt_of_le_of_lt hF (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) hm))
  · exact ⟨univ, univ, ⟨⟨0, hm⟩, mem_univ _⟩, ⟨⟨0, hn⟩, mem_univ _⟩, ht.symm⟩
  · obtain ⟨B, A, hB, hA, he⟩ := two_lists_equal_sum_of_larger_total g f hg hf ht
      (lt_of_le_of_lt hG (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self m) hn))
    exact ⟨A, B, hA, hB, he.symm⟩

/-- Opposite length form of the two-list lemma. -/
theorem two_lists_equal_sum_of_lengths (f : Fin m → ℕ) (g : Fin n → ℕ)
    (hm : 0 < m) (hn : 0 < n)
    (hf : ∀ i, 0 < f i ∧ f i ≤ n) (hg : ∀ j, 0 < g j ∧ g j ≤ m) :
    ∃ A : Finset (Fin m), ∃ B : Finset (Fin n),
      A.Nonempty ∧ B.Nonempty ∧ ∑ i ∈ A, f i = ∑ j ∈ B, g j := by
  apply two_lists_equal_sum_of_averages f g hm hn (fun i => (hf i).1) (fun j => (hg j).1)
  · simpa only [card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using
      sum_le_card_nsmul univ f n (fun i _ => (hf i).2)
  · simpa only [card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] using
      sum_le_card_nsmul univ g m (fun j _ => (hg j).2)

/-- Section 2.5. Two positive lists with each entry bounded by the length
of the opposite list have a common positive subset sum. -/
theorem two_lists_equal_sum {a b : ℕ} (f : Fin m → ℕ) (g : Fin n → ℕ)
    (ha : 0 < a) (hb : 0 < b) (hm : b ≤ m) (hn : a ≤ n)
    (hf : ∀ i, 0 < f i ∧ f i ≤ a) (hg : ∀ j, 0 < g j ∧ g j ≤ b) :
    ∃ A : Finset (Fin m), ∃ B : Finset (Fin n),
      A.Nonempty ∧ B.Nonempty ∧ ∑ i ∈ A, f i = ∑ j ∈ B, g j := by
  exact two_lists_equal_sum_of_lengths f g (lt_of_lt_of_le hb hm) (lt_of_lt_of_le ha hn)
    (fun i => ⟨(hf i).1, (hf i).2.trans hn⟩) (fun j => ⟨(hg j).1, (hg j).2.trans hm⟩)

end
end BDR
