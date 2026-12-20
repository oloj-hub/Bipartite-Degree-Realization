import BDR.Tests
import Mathlib.Data.Finset.Union

/-!
# Extending a contact graph to whole ranges of blocks

Each block asks about a closed range of targets. Consecutive ranges
can overlap at an endpoint, but their interiors are disjoint. We copy
the minimum target to every bag of the source, and copy the source of
each nonsingleton range to the bags of all its targets. This multiplies
bag sizes by at most four.
-/

namespace BDR.Sharp

variable {n m k r : ℕ} {G H : SimpleGraph (Grade m)} {p q : Grade m → Grade m}

/-- What a single occurrence of block `x` contributes to its bag. -/
private def copies (p q : Grade m → Grade m) (x : Grade m) : Finset (Grade m) :=
  insert x (insert (p x) ((Finset.univ.filter fun i => p i ≤ x ∧ x < q i) ∪
    (Finset.univ.filter fun i => p i < x ∧ x ≤ q i)))

private theorem mem_copies {x v : Grade m} :
    v ∈ copies p q x ↔ v = x ∨ v = p x ∨ (p v < q v ∧ p v ≤ x ∧ x ≤ q v) := by
  simp only [copies, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro (⟨hp, hq⟩ | ⟨hp, hq⟩)
    · exact ⟨hp.trans_lt hq, hp, hq.le⟩
    · exact ⟨hp.trans_le hq, hp.le, hq⟩
  · rintro ⟨hlt, hp, hq⟩
    rcases hp.eq_or_lt with he | h
    · exact Or.inl ⟨hp, he ▸ hlt⟩
    · exact Or.inr ⟨h, hq⟩

private theorem copies_card (sep : ∀ i j, i < j → q j ≤ p i) (s : Finset (Grade m)) :
    (s.biUnion (copies p q)).card ≤ 4 * s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have low : (Finset.univ.filter fun i => p i ≤ x ∧ x < q i).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      obtain ⟨hi₁, hi₂⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨hj₁, hj₂⟩ := (Finset.mem_filter.mp hj).2
      exact le_antisymm (le_of_not_gt (fun h => hi₂.not_ge ((sep j i h).trans hj₁)))
        (le_of_not_gt (fun h => hj₂.not_ge ((sep i j h).trans hi₁)))
    have high : (Finset.univ.filter fun i => p i < x ∧ x ≤ q i).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      obtain ⟨hi₁, hi₂⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨hj₁, hj₂⟩ := (Finset.mem_filter.mp hj).2
      exact le_antisymm (le_of_not_gt (fun h => hj₁.not_ge (hi₂.trans (sep j i h))))
        (le_of_not_gt (fun h => hi₁.not_ge (hj₂.trans (sep i j h))))
    have single : (copies p q x).card ≤ 4 := by
      unfold copies
      apply (Finset.card_insert_le _ _).trans
      apply Nat.succ_le_succ
      apply (Finset.card_insert_le _ _).trans
      apply Nat.succ_le_succ
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add low high)
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hx]
    apply (Finset.card_union_le _ _).trans
    omega

/-- Away from a bag missing both endpoints, a contact cannot cross
from one side of the bag to the other. -/
private theorem same_side {bags : Fin r → Finset (Grade m)}
    (dec : IsPathDecomposition G bags) (j : Fin r) {a b : Grade m}
    (ha : a ∉ bags j) (hb : b ∉ bags j) (hab : G.Adj a b ∨ a = b) :
    (∃ i, i ≤ j ∧ a ∈ bags i) ↔ (∃ i, i ≤ j ∧ b ∈ bags i) := by
  rcases hab with adj | rfl
  · obtain ⟨l, hla, hlb⟩ := dec.edge adj
    rcases le_total l j with h | h
    · exact iff_of_true ⟨l, h, hla⟩ ⟨l, h, hlb⟩
    · constructor
      · rintro ⟨i, hi, hai⟩
        exact (ha (dec.interval hi h hai hla)).elim
      · rintro ⟨i, hi, hbi⟩
        exact (hb (dec.interval hi h hbi hlb)).elim
  · exact Iff.rfl

private theorem along_path (P : Grade m → Prop) {a b : Grade m} (hab : a ≤ b)
    (step : ∀ i j : Grade m, a ≤ i → j ≤ b → i.val + 1 = j.val → (P i ↔ P j)) :
    P a ↔ P b := by
  induction b using Fin.induction with
  | zero => rw [show a = 0 from le_antisymm hab (Fin.zero_le a)]
  | succ t ih =>
    rcases hab.eq_or_lt with he | hlt
    · rw [he]
    have h : a ≤ t.castSucc := Fin.le_def.mpr (Nat.lt_succ_iff.mp hlt)
    have ht : t.castSucc ≤ t.succ := Fin.le_def.mpr (Nat.le_succ _)
    exact (ih h (fun i j hi hj => step i j hi (hj.trans ht))).trans
      (step _ _ h le_rfl rfl)

private theorem extend_ranges (hw : HasPathwidthAtMost G k)
    (ordered : ∀ i, p i ≤ q i) (sep : ∀ i j, i < j → q j ≤ p i)
    (pub : ∀ i j : Grade m, i.val + 1 = j.val → G.Adj i j)
    (anchor : ∀ x, ∃ a, a ≤ x ∧ p a = p x ∧ (G.Adj a (p x) ∨ a = p x))
    (edges : ∀ i j, H.Adj i j → G.Adj i j ∨ (p i ≤ j ∧ j ≤ q i) ∨
      (p j ≤ i ∧ i ≤ q j)) :
    HasPathwidthAtMost H (4 * (k+1) - 1) := by
  have anti : Antitone p := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (ordered j).trans (sep i j h)
  obtain ⟨r, bags, dec, bound⟩ := hw
  let wide := fun i => (bags i).biUnion (copies p q)
  have keep {x : Grade m} {i : Fin r} (h : x ∈ bags i) : x ∈ wide i :=
    Finset.mem_biUnion.mpr ⟨x, h, mem_copies.mpr (Or.inl rfl)⟩
  have meet {x y : Grade m} (hx : p x ≤ y ∧ y ≤ q x) : ∃ i, x ∈ wide i ∧ y ∈ wide i := by
    rcases hx.1.eq_or_lt with he | hlt
    · obtain ⟨i, hi⟩ := dec.cover x
      exact ⟨i, keep hi, Finset.mem_biUnion.mpr ⟨x, hi,
        mem_copies.mpr (Or.inr (Or.inl he.symm))⟩⟩
    · obtain ⟨i, hi⟩ := dec.cover y
      exact ⟨i, Finset.mem_biUnion.mpr ⟨y, hi, mem_copies.mpr
        (Or.inr (Or.inr ⟨hlt.trans_le hx.2, hx⟩))⟩, keep hi⟩
  refine ⟨r, wide, ?_, ?_⟩
  · constructor
    · intro v
      obtain ⟨i, hi⟩ := dec.cover v
      exact ⟨i, keep hi⟩
    · intro u v huv
      rcases edges u v huv with adj | h | h
      · obtain ⟨i, hi, hj⟩ := dec.edge adj
        exact ⟨i, keep hi, keep hj⟩
      · exact meet h
      · obtain ⟨i, hi, hj⟩ := meet h
        exact ⟨i, hj, hi⟩
    · intro v i j l hij hjl hi hl
      by_contra absent
      have missing (x : Grade m) (hx : v ∈ copies p q x) : x ∉ bags j :=
        fun h => absent (Finset.mem_biUnion.mpr ⟨x, h, hx⟩)
      let left := fun x => ∃ t, t ≤ j ∧ x ∈ bags t
      have mv := missing v (mem_copies.mpr (Or.inl rfl))
      have walk {a b : Grade m} (hab : a ≤ b)
          (h : ∀ z, a ≤ z → z ≤ b → v ∈ copies p q z) : left a ↔ left b := by
        apply along_path left hab
        intro x y hx hy hxy
        have le : x ≤ y := Fin.le_def.mpr ((Nat.le_succ _).trans_eq hxy)
        exact same_side dec j (missing x (h x hx (le.trans hy)))
          (missing y (h y (hx.trans le) hy)) (Or.inl (pub x y hxy))
      have linked (x : Grade m) (hx : v ∈ copies p q x) : left x ↔ left v := by
        rcases mem_copies.mp hx with rfl | he | ⟨strict, low, high⟩
        · exact Iff.rfl
        · -- A minimum target can occur on a whole interval of sources.
          obtain ⟨a, ha, hp, edge⟩ := anchor x
          rw [← he] at edge
          have fiber (z : Grade m) (hz : a ≤ z) (hz' : z ≤ x) : v ∈ copies p q z := by
            apply mem_copies.mpr
            exact Or.inr (Or.inl (he.trans (le_antisymm (anti hz') ((anti hz).trans_eq hp))))
          exact (walk ha fiber).symm.trans
            (same_side dec j (missing a (fiber a le_rfl ha)) mv edge)
        · -- The anchor of a nonsingleton range must be the source itself.
          obtain ⟨a, ha, hp, edge⟩ := anchor v
          have hav : a = v := ha.eq_or_lt.resolve_right fun h =>
            strict.not_ge ((sep a v h).trans_eq hp)
          subst a
          have targets (z : Grade m) (hz : p v ≤ z) (hz' : z ≤ x) : v ∈ copies p q z :=
            mem_copies.mpr (Or.inr (Or.inr ⟨strict, hz, hz'.trans high⟩))
          exact (walk low targets).symm.trans
            (same_side dec j mv (missing _ (targets _ le_rfl low)) edge).symm
      obtain ⟨x, hx, hxv⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨y, hy, hyv⟩ := Finset.mem_biUnion.mp hl
      have lv : left v := (linked x hxv).mp ⟨i, hij, hx⟩
      obtain ⟨a, ha, hay⟩ := (linked y hyv).mpr lv
      exact missing y hyv (dec.interval ha hjl hay hy)
  · intro i
    apply (copies_card sep (bags i)).trans
    have hi := bound i
    omega

/-- Contract an antitone list of comparisons into consecutive blocks.
The anchor of each comparison lies at or before its source. All queries
between the two endpoint targets of a block can be added at once. -/
theorem range_width (hw : HasPathwidthAtMost G k)
    (b : Grade n → Grade m) (c : Grade n → Grade n) (l u : Grade m → Grade n)
    (hb : Monotone b) (hs : Function.Surjective b) (hc : Antitone c)
    (hf : ∀ i y, b y = i ↔ l i ≤ y ∧ y ≤ u i)
    (pub : ∀ i j : Grade m, i.val + 1 = j.val → G.Adj i j)
    (anchor : ∀ y, ∃ a, a ≤ y ∧ c a = c y ∧
      (G.Adj (b a) (b (c y)) ∨ b a = b (c y)))
    (edges : ∀ i j, H.Adj i j → G.Adj i j ∨
      (b (c (u i)) ≤ j ∧ j ≤ b (c (l i))) ∨ (b (c (u j)) ≤ i ∧ i ≤ b (c (l j)))) :
    HasPathwidthAtMost H (4 * (k+1) - 1) := by
  have hlu (i : Grade m) : l i ≤ u i := by
    obtain ⟨y, hy⟩ := hs i
    obtain ⟨hl, hu⟩ := (hf i y).mp hy
    exact hl.trans hu
  have hu (i : Grade m) : b (u i) = i := (hf i _).mpr ⟨hlu i, le_rfl⟩
  have hl (i : Grade m) : b (l i) = i := (hf i _).mpr ⟨le_rfl, hlu i⟩
  have ordered (i : Grade m) : b (c (u i)) ≤ b (c (l i)) := hb (hc (hlu i))
  have sep (i j : Grade m) (h : i < j) : b (c (l j)) ≤ b (c (u i)) := by
    have hlt : b (u i) < b (l j) := by rw [hu, hl]; exact h
    exact hb (hc (hb.reflect_lt hlt).le)
  refine extend_ranges (p := fun i => b (c (u i))) (q := fun i => b (c (l i)))
    hw ordered sep pub ?_ edges
  intro x
  obtain ⟨a, ha, he, edge⟩ := anchor (u x)
  have hax := (hb ha).trans_eq (hu x)
  refine ⟨b a, hax, ?_, edge⟩
  rcases hax.eq_or_lt with h | h
  · rw [h]
  · have hle : a ≤ u (b a) := ((hf _ _).mp rfl).2
    exact le_antisymm ((hb (hc hle)).trans_eq (congrArg b he))
      ((ordered x).trans (sep _ _ h))

end BDR.Sharp
