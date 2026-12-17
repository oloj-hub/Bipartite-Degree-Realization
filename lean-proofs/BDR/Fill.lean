import BDR.Pathwidth
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Prod.Lex

/-!
# Restoring omitted grades of the public path

For each gap between consecutive represented grades, choose a bag containing
both endpoints.  Repeat each old bag in grade order.  Within the repetitions
of the chosen bag, insert each missing grade at the two instants corresponding
to its public edges.  At most two new vertices appear at any instant.
-/

namespace BDR

open Finset

variable {n m k : ℕ} {G H : SimpleGraph (Fin (n+1))}

/-- Assign each missing grade to the common bag of its nearest represented
neighbors.  The two ends of a public edge then agree on an old bag. -/
private theorem gap_assignment {bags : Fin m → Finset (Fin (n+1))}
    (dec : IsPathDecomposition G bags) (S : Finset (Fin (n+1)))
    (h0 : 0 ∈ S) (hn : Fin.last n ∈ S)
    (jump : ∀ a ∈ S, ∀ b ∈ S, a < b → (∀ c ∈ S, a < c → c < b → False) → G.Adj a b) :
    ∃ time : Fin (n+1) → Fin m, ∀ u v : Fin (n+1), u.val + 1 = v.val → ∃ q,
      ((u ∈ S ∧ u ∈ bags q) ∨ (u ∉ S ∧ time u = q)) ∧
      ((v ∈ S ∧ v ∈ bags q) ∨ (v ∉ S ∧ time v = q)) := by
  classical
  have left (u : Fin (n+1)) :
      ∃ a ∈ S, a ≤ u ∧ ∀ c ∈ S, c ≤ u → c ≤ a := by
    obtain ⟨a, ha, hm⟩ := (S.filter (· ≤ u)).exists_max_image id
      ⟨0, mem_filter.mpr ⟨h0, Fin.zero_le u⟩⟩
    obtain ⟨h, hu⟩ := mem_filter.mp ha
    exact ⟨a, h, hu, fun c hc hcu => hm c (mem_filter.mpr ⟨hc, hcu⟩)⟩
  have right (v : Fin (n+1)) :
      ∃ b ∈ S, v ≤ b ∧ ∀ c ∈ S, v ≤ c → b ≤ c := by
    obtain ⟨b, hb, hm⟩ := (S.filter (v ≤ ·)).exists_min_image id
      ⟨Fin.last n, mem_filter.mpr ⟨hn, Fin.le_last v⟩⟩
    obtain ⟨h, hv⟩ := mem_filter.mp hb
    exact ⟨b, h, hv, fun c hc hvc => hm c (mem_filter.mpr ⟨hc, hvc⟩)⟩
  have joint (a b : Fin (n+1)) : ∃ q, G.Adj a b → a ∈ bags q ∧ b ∈ bags q := by
    by_cases h : G.Adj a b
    · obtain ⟨q, hq⟩ := dec.edge h
      exact ⟨q, fun _ => hq⟩
    · obtain ⟨q, _⟩ := dec.cover a
      exact ⟨q, fun h' => (h h').elim⟩
  choose L hL leL maxL using left
  choose R hR leR minR using right
  choose pair common using joint
  refine ⟨fun v => pair (L v) (R v), ?_⟩
  intro u v huv
  have lu := leL u
  have rv := leR v
  have adj : G.Adj (L u) (R v) := by
    refine jump _ (hL u) _ (hR v) (by omega) ?_
    intro c hc hl hr
    by_cases h : c ≤ u
    · exact (not_lt_of_ge (maxL u c hc h)) hl
    · exact (not_lt_of_ge (minR v c hc (by omega))) hr
  obtain ⟨hl, hr⟩ := common _ _ adj
  have move {a b : Fin (n+1)} {q : Fin m} (he : a = b) (ha : a ∈ bags q) :
      b ∈ bags q := he ▸ ha
  refine ⟨pair (L u) (R v), ?_, ?_⟩
  · by_cases hu : u ∈ S
    · have he := le_antisymm lu (maxL u u hu le_rfl)
      exact Or.inl ⟨hu, move he hl⟩
    · have hne : R u ≠ u := fun he => hu (he ▸ hR u)
      have := leR u
      have he := le_antisymm (minR u _ (hR v) (by omega)) (minR v _ (hR u) (by omega))
      exact Or.inr ⟨hu, congrArg (pair (L u)) he⟩
  · by_cases hv : v ∈ S
    · have he := le_antisymm (minR v v hv le_rfl) rv
      exact Or.inl ⟨hv, move he hr⟩
    · have hne : L v ≠ v := fun he => hv (he ▸ hL v)
      have := leL v
      have he := le_antisymm (maxL u _ (hL v) (by omega)) (maxL v _ (hL u) (by omega))
      exact Or.inr ⟨hv, congrArg (fun a => pair a (R v)) he⟩

private def fillBag (bags : Fin m → Finset (Fin (n+1))) (S : Finset (Fin (n+1)))
    (time : Fin (n+1) → Fin m) (q : Fin m) (i : Fin (n+1)) : Finset (Fin (n+1)) :=
  (bags q ∩ S) ∪ univ.filter fun v =>
    v ∉ S ∧ time v = q ∧ (v.val = i.val ∨ v.val = i.val + 1)

private theorem mem_fillBag {bags : Fin m → Finset (Fin (n+1))}
    {S : Finset (Fin (n+1))} {time : Fin (n+1) → Fin m} {q : Fin m} {i v : Fin (n+1)} :
    v ∈ fillBag bags S time q i ↔ (v ∈ bags q ∧ v ∈ S) ∨
      (v ∉ S ∧ time v = q ∧ (v.val = i.val ∨ v.val = i.val + 1)) := by
  simp [fillBag]

private theorem card_fillBag (bags : Fin m → Finset (Fin (n+1)))
    (S : Finset (Fin (n+1))) (time : Fin (n+1) → Fin m) (q : Fin m) (i : Fin (n+1)) :
    (fillBag bags S time q i).card ≤ (bags q).card + 2 := by
  let j : Fin (n+1) := ⟨min (i.val + 1) n, by omega⟩
  have sub : fillBag bags S time q i ⊆ insert i (insert j (bags q)) := by
    intro v hv
    rw [mem_insert, mem_insert]
    rcases mem_fillBag.mp hv with ⟨h, _⟩ | ⟨_, _, h | h⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext (by dsimp [j]; omega)))
  have h₁ := card_insert_le i (insert j (bags q))
  have h₂ := card_insert_le j (bags q)
  exact (card_le_card sub).trans (by omega)

/-- Restore the public path through all grades.  The represented grades
include both endpoints, and every consecutive represented pair already
shares a bag.  The added path vertices cost at most two places per bag. -/
theorem HasPathwidthAtMost.fill (hw : HasPathwidthAtMost G k)
    (S : Finset (Fin (n+1))) (h0 : 0 ∈ S) (hn : Fin.last n ∈ S)
    (jump : ∀ a ∈ S, ∀ b ∈ S, a < b → (∀ c ∈ S, a < c → c < b → False) → G.Adj a b)
    (edges : ∀ u v, H.Adj u v →
      (u ∈ S ∧ v ∈ S ∧ G.Adj u v) ∨ u.val + 1 = v.val ∨ v.val + 1 = u.val) :
    HasPathwidthAtMost H (k + 2) := by
  obtain ⟨m, bags, dec, bound⟩ := hw
  obtain ⟨time, edge⟩ := gap_assignment dec S h0 hn jump
  -- The first coordinate is the old bag, the second the public edge.
  let idx := Fintype.orderIsoFinOfCardEq (Fin m ×ₗ Fin (n+1)) rfl
  let pos := fun i => ofLex (idx i)
  let B := fun i => fillBag bags S time (pos i).1 (pos i).2
  have hit (q : Fin m) (z : Fin (n+1)) : ∃ i, B i = fillBag bags S time q z := by
    refine ⟨idx.symm (toLex (q,z)), ?_⟩
    simp only [B, pos, OrderIso.apply_symm_apply, ofLex_toLex]
  have pub (u v : Fin (n+1)) (huv : u.val + 1 = v.val) : ∃ i, u ∈ B i ∧ v ∈ B i := by
    obtain ⟨q, hu, hv⟩ := edge u v huv
    obtain ⟨i, hi⟩ := hit q u
    refine ⟨i, ?_⟩
    rw [hi, mem_fillBag, mem_fillBag]
    constructor
    · exact hu.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.1, h.2, Or.inl rfl⟩)
    · exact hv.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.1, h.2, Or.inr huv.symm⟩)
  refine ⟨_, B, ?_, ?_⟩
  · constructor
    · intro v
      by_cases hv : v ∈ S
      · obtain ⟨q, hq⟩ := dec.cover v
        obtain ⟨i, hi⟩ := hit q v
        exact ⟨i, hi.symm ▸ mem_fillBag.mpr (Or.inl ⟨hq, hv⟩)⟩
      · obtain ⟨i, hi⟩ := hit (time v) v
        refine ⟨i, ?_⟩
        rw [hi, mem_fillBag]
        exact Or.inr ⟨hv, rfl, Or.inl rfl⟩
    · intro u v huv
      rcases edges u v huv with ⟨hu, hv, adj⟩ | h | h
      · obtain ⟨q, hqu, hqv⟩ := dec.edge adj
        obtain ⟨i, hi⟩ := hit q u
        refine ⟨i, ?_⟩
        rw [hi, mem_fillBag, mem_fillBag]
        exact ⟨Or.inl ⟨hqu, hu⟩, Or.inl ⟨hqv, hv⟩⟩
      · exact pub _ _ h
      · obtain ⟨i, hi⟩ := pub _ _ h
        exact ⟨i, hi.symm⟩
    · intro v i j l hij hjl hi hl
      have h₁ := Prod.Lex.le_iff.mp (idx.monotone hij)
      have h₂ := Prod.Lex.le_iff.mp (idx.monotone hjl)
      dsimp only [B, pos] at hi hl ⊢
      rw [mem_fillBag] at hi hl ⊢
      rcases hi with ⟨hai, hv⟩ | ⟨hv, hti, hvi⟩ <;>
        rcases hl with ⟨hal, hv'⟩ | ⟨hv', htl, hvl⟩
      · exact Or.inl ⟨dec.interval (by omega) (by omega) hai hal, hv⟩
      · exact (hv' hv).elim
      · exact (hv hv').elim
      · exact Or.inr ⟨hv, by omega, by omega⟩
  · intro i
    have := bound (pos i).1
    exact (card_fillBag bags S time (pos i).1 (pos i).2).trans (by omega)

end BDR
