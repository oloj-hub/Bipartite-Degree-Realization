import BDR.Pathwidth

/-!
# Extending comparisons over intervals of grades

A comparison with one representative of a consecutive set of grades
can be extended to all grades of the set. The decomposition keeps the
original bags and adds the comparison targets of the grades in each bag.
-/

namespace BDR

variable {n k m : ℕ} {G H : SimpleGraph (Fin (n + 1))}
  {c : Fin (n + 1) → Fin (n + 1)}

/-- A predicate that agrees at consecutive members of a fiber agrees
throughout the fiber, provided that the fiber is an interval. -/
private theorem fiber_agreement
    (fiber : ∀ i j l, i ≤ j → j ≤ l → c i = c l → c i = c j)
    {v : Fin (n + 1)} (P : Fin (n + 1) → Prop)
    (step : ∀ i j, c i = v → c j = v → i.val + 1 = j.val → (P i ↔ P j))
    {i l : Fin (n + 1)} (hi : c i = v) (hl : c l = v) : P i ↔ P l := by
  have forward (x y : Fin (n + 1)) (hx : c x = v) (hy : c y = v) (hle : x ≤ y) :
      P x ↔ P y := by
    induction y using Fin.induction with
    | zero => rw [show x = 0 from le_antisymm hle (Fin.zero_le x)]
    | succ a ih =>
      rcases hle.eq_or_lt with he | hlt
      · rw [he]
      have hxa : x ≤ a.castSucc := Fin.le_def.mpr (Nat.lt_succ_iff.mp hlt)
      have ha : c a.castSucc = v :=
        (fiber x a.castSucc a.succ hxa (Fin.le_def.mpr (Nat.le_succ _))
          (hx.trans hy.symm)).symm.trans hx
      exact (ih ha hxa).trans (step _ _ ha hy rfl)
  rcases le_total i l with h | h
  · exact forward i l hi hl h
  · exact (forward l i hl hi h).symm

/-- Two adjacent vertices absent at a given bag are on the same side
of that bag in a path decomposition. -/
private theorem same_side {bags : Fin m → Finset (Fin (n + 1))}
    (dec : IsPathDecomposition G bags) (j : Fin m) {a b : Fin (n + 1)}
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

private def enlarged (c : Fin (n + 1) → Fin (n + 1)) (s : Finset (Fin (n + 1))) :=
  s ∪ s.image c

private theorem mem_enlarged {v : Fin (n + 1)} {s : Finset (Fin (n + 1))} :
    v ∈ enlarged c s ↔ ∃ x ∈ s, x = v ∨ c x = v := by
  simp only [enlarged, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨x, hx, hv⟩)
    · exact ⟨v, h, Or.inl rfl⟩
    · exact ⟨x, hx, Or.inr hv⟩
  · rintro ⟨x, hx, rfl | h⟩
    · exact Or.inl hx
    · exact Or.inr ⟨x, hx, h⟩

/-- Copy each comparison target into the bags of every vertex of its
fiber. An anchor in each nonempty fiber links its bags to those of the
target. The width bound follows by counting at most one copy per entry. -/
theorem HasPathwidthAtMost.stretch (hw : HasPathwidthAtMost G k)
    (c : Fin (n + 1) → Fin (n + 1))
    (pub : ∀ i j : Fin (n + 1), i.val + 1 = j.val → G.Adj i j)
    (edges : ∀ u v, H.Adj u v → u = v ∨ G.Adj u v ∨ c u = v ∨ c v = u)
    (fiber : ∀ i j l, i ≤ j → j ≤ l → c i = c l → c i = c j)
    (anchor : ∀ i, ∃ j, c j = c i ∧ (G.Adj j (c i) ∨ j = c i)) :
    HasPathwidthAtMost H (2 * (k + 1) - 1) := by
  obtain ⟨m, bags, dec, bound⟩ := hw
  have keep {x : Fin (n + 1)} {i : Fin m} (h : x ∈ bags i) : x ∈ enlarged c (bags i) :=
    mem_enlarged.mpr ⟨x, h, Or.inl rfl⟩
  refine ⟨m, fun i => enlarged c (bags i), ?_, ?_⟩
  · constructor
    · intro v
      obtain ⟨i, hi⟩ := dec.cover v
      exact ⟨i, keep hi⟩
    · intro u v huv
      rcases edges u v huv with rfl | adj | he | he
      · exact (huv.ne rfl).elim
      · obtain ⟨i, hi, hj⟩ := dec.edge adj
        exact ⟨i, keep hi, keep hj⟩
      · obtain ⟨i, hi⟩ := dec.cover u
        exact ⟨i, keep hi, mem_enlarged.mpr ⟨u, hi, Or.inr he⟩⟩
      · obtain ⟨i, hi⟩ := dec.cover v
        exact ⟨i, mem_enlarged.mpr ⟨v, hi, Or.inr he⟩, keep hi⟩
    · intro v i j l hij hjl hi hl
      by_contra absent
      -- All vertices whose bags can contribute v must lie on the same
      -- side of a bag missing v, since none of them is in that bag.
      have missing (x : Fin (n + 1)) (hx : x = v ∨ c x = v) : x ∉ bags j :=
        fun h => absent (mem_enlarged.mpr ⟨x, h, hx⟩)
      let left := fun x => ∃ a, a ≤ j ∧ x ∈ bags a
      have linked (x : Fin (n + 1)) (hx : x = v ∨ c x = v) : left x ↔ left v := by
        rcases hx with rfl | hc
        · exact Iff.rfl
        obtain ⟨a, ha, link⟩ := anchor x
        rw [hc] at ha link
        have walk : left x ↔ left a := by
          apply fiber_agreement fiber left _ hc ha
          intro p q hp hq hadj
          exact same_side dec j (missing p (Or.inr hp)) (missing q (Or.inr hq))
            (Or.inl (pub p q hadj))
        exact walk.trans (same_side dec j (missing a (Or.inr ha)) (missing v (Or.inl rfl)) link)
      obtain ⟨x, hx, hxv⟩ := mem_enlarged.mp hi
      obtain ⟨y, hy, hyv⟩ := mem_enlarged.mp hl
      have lv : left v := (linked x hxv).mp ⟨i, hij, hx⟩
      obtain ⟨a, ha, hay⟩ := (linked y hyv).mpr lv
      exact missing y hyv (dec.interval ha hjl hay hy)
  · intro i
    have hcard : (enlarged c (bags i)).card ≤ (bags i).card + (bags i).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    apply hcard.trans
    have hi := bound i
    omega

/-- The interval-cover formulation allows empty intervals. Because the
cover is disjoint and `c` is total, each interval equals the corresponding
fiber of `c`. -/
theorem HasPathwidthAtMost.stretch_of_intervals (hw : HasPathwidthAtMost G k)
    (c : Fin (n + 1) → Fin (n + 1)) (I : Fin (n + 1) → Finset (Fin (n + 1)))
    (pub : ∀ i j : Fin (n + 1), i.val + 1 = j.val → G.Adj i j)
    (edges : ∀ u v, H.Adj u v → u = v ∨ G.Adj u v ∨ c u = v ∨ c v = u)
    (cover : ∀ i, i ∈ I (c i))
    (interval : ∀ v, Set.OrdConnected (I v : Set (Fin (n + 1))))
    (disjoint : Pairwise fun u v => Disjoint (I u) (I v))
    (anchor : ∀ v, (I v).Nonempty → ∃ j ∈ I v, G.Adj j v ∨ j = v) :
    HasPathwidthAtMost H (2 * (k + 1) - 1) := by
  have target {j v} (hj : j ∈ I v) : c j = v := by
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint hne) (cover j) hj
  apply hw.stretch c pub edges
  · intro i j l hij hjl he
    have hl : l ∈ I (c i) := he.symm ▸ cover l
    exact (target ((interval (c i)).out' (cover i) hl ⟨hij, hjl⟩)).symm
  · intro i
    obtain ⟨j, hj, hadj⟩ := anchor (c i) ⟨i, cover i⟩
    exact ⟨j, target hj, hadj⟩

end BDR

