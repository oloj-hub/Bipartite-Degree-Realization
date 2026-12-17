import BDR.Layout
import Mathlib.Data.Finset.Max

/-!
# A common order of contacts

For any nonempty set of remaining contacts, some contact comes first on
both of its incident rows.  Remove such a contact, give it the earliest
time, and repeat.  This constructs a simultaneous merge of the row lists.
-/

namespace BDR.Layout

open Finset

variable {E : Type}

/-- Orders on consecutive rows agree on their common contacts.  To find
a contact first on both rows, take the highest index at which the first
contact goes to the next row.  If some contact is earlier on the next row,
the first one there must also go forward, contradicting maximality. -/
private theorem first_contact (r : E → ℕ) (p : ℕ → E → ℕ)
    (agree : ∀ i a b, r a = i → r b = i → p (i+1) a < p (i+1) b → p i a < p i b)
    (s : Finset E) (hs : s.Nonempty) :
    ∃ e ∈ s, ∀ a ∈ s, ∀ i, (r a = i ∨ r a + 1 = i) → (r e = i ∨ r e + 1 = i) →
      p i e ≤ p i a := by
  classical
  let first := fun e => ∀ a ∈ s, (r a = r e ∨ r a + 1 = r e) → p (r e) e ≤ p (r e) a
  have hfirst : (s.filter first).Nonempty := by
    obtain ⟨b, hb, hmin⟩ := s.exists_min_image r hs
    obtain ⟨e, he, hemin⟩ := (s.filter fun e => r e = r b).exists_min_image
      (p (r b)) ⟨b, mem_filter.mpr ⟨hb, rfl⟩⟩
    obtain ⟨hes, her⟩ := mem_filter.mp he
    refine ⟨e, mem_filter.mpr ⟨hes, ?_⟩⟩
    intro a ha hra
    have := hmin a ha
    rw [her]
    exact hemin a (mem_filter.mpr ⟨ha, by omega⟩)
  obtain ⟨e, he, hmax⟩ := (s.filter first).exists_max_image r hfirst
  obtain ⟨hes, hef⟩ := mem_filter.mp he
  refine ⟨e, hes, ?_⟩
  intro a ha i hra hre
  rcases hre with rfl | rfl
  · exact hef a ha hra
  · let next := s.filter fun b => r b = r e + 1 ∨ r b + 1 = r e + 1
    have hnext : next.Nonempty := ⟨e, mem_filter.mpr ⟨hes, Or.inr rfl⟩⟩
    obtain ⟨b, hb, hmin⟩ := next.exists_min_image (p (r e + 1)) hnext
    obtain ⟨hbs, hbr⟩ := mem_filter.mp hb
    refine le_trans ?_ (hmin a (mem_filter.mpr ⟨ha, hra⟩))
    by_contra! hlt
    rcases hbr with hbr | hbr
    · have hbf : first b := by
        intro c hc hrc
        rw [hbr] at hrc ⊢
        exact hmin c (mem_filter.mpr ⟨hc, hrc⟩)
      have := hmax b (mem_filter.mpr ⟨hbs, hbf⟩)
      omega
    · have hbe := Nat.succ.inj hbr
      exact (not_lt_of_ge (hef b hbs (Or.inl hbe))) (agree _ _ _ hbe rfl hlt)

private theorem merge_rows (r : E → ℕ) (p : ℕ → E → ℕ)
    (agree : ∀ i a b, r a = i → r b = i → p (i+1) a < p (i+1) b → p i a < p i b)
    (s : Finset E) :
    ∃ t : E → ℕ, (∀ a ∈ s, ∀ b ∈ s, t a = t b → a = b) ∧
      ∀ a ∈ s, ∀ b ∈ s, ∀ i, (r a = i ∨ r a + 1 = i) → (r b = i ∨ r b + 1 = i) →
        p i a < p i b → t a < t b := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨e, he, hfirst⟩ := first_contact r p agree s hs
      obtain ⟨t, hinj, hm⟩ := ih (s.erase e) (erase_ssubset he)
      refine ⟨fun a => if a = e then 0 else t a + 1, ?_, ?_⟩
      · intro a ha b hb hab
        by_cases hae : a = e <;> by_cases hbe : b = e <;> simp [hae, hbe] at hab ⊢
        exact hinj a (mem_erase.mpr ⟨hae, ha⟩) b (mem_erase.mpr ⟨hbe, hb⟩) hab
      · intro a ha b hb i hia hib hab
        have hbe : b ≠ e := by
          rintro rfl
          exact (not_lt_of_ge (hfirst a ha i hia hib)) hab
        simp only [if_neg hbe]
        split
        · exact Nat.succ_pos _
        · next hae =>
            exact Nat.succ_lt_succ (hm a (mem_erase.mpr ⟨hae, ha⟩)
              b (mem_erase.mpr ⟨hbe, hb⟩) i hia hib hab)
    · exact ⟨fun _ => 0, fun a ha => (hs ⟨a, ha⟩).elim, fun a ha => (hs ⟨a, ha⟩).elim⟩

/-- A single injective time order respects all of the row lists. -/
theorem Rows.times [Fintype E] {x y r : E → ℕ} {tag : E → Bool}
    (h : Rows x y tag r) (ord : Ordered x y tag) : ∃ time, Times x y r time := by
  let p := fun (i : ℕ) => if i % 2 = 0 then x else y
  have agree : ∀ i a b, r a = i → r b = i → p (i+1) a < p (i+1) b → p i a < p i b := by
    intro i a b ha hb
    have ht := h.same a b (ha.trans hb.symm)
    by_cases hi : i % 2 = 0
    · have hi' : (i+1) % 2 ≠ 0 := by omega
      simp only [p, if_pos hi, if_neg hi']
      intro hy
      rcases lt_trichotomy (x a) (x b) with hx | hx | hx
      · exact hx
      · cases ord.injX hx
        exact (lt_irrefl _ hy).elim
      · exact (lt_asymm hy (ord.mono b a ht.symm hx)).elim
    · have hi' : (i+1) % 2 = 0 := by omega
      simp only [p, if_neg hi, if_pos hi']
      exact ord.mono a b ht
  obtain ⟨time, hinj, hm⟩ := merge_rows r p agree univ
  refine ⟨time, fun {a b} => hinj a (mem_univ _) b (mem_univ _), ?_, ?_⟩
  · intro a b hab hlt
    have rowX (e : E) : (r e = xr r e ∨ r e + 1 = xr r e) ∧ xr r e % 2 = 0 := by
      unfold xr
      split <;> omega
    apply hm a (mem_univ _) b (mem_univ _) (xr r a) (rowX a).1 (hab.symm ▸ (rowX b).1)
    simpa only [p, if_pos (rowX a).2] using hlt
  · intro a b hab hlt
    have rowY (e : E) : (r e = yr r e ∨ r e + 1 = yr r e) ∧ yr r e % 2 ≠ 0 := by
      unfold yr
      split <;> omega
    apply hm a (mem_univ _) b (mem_univ _) (yr r a) (rowY a).1 (hab.symm ▸ (rowY b).1)
    simpa only [p, if_neg (rowY a).2] using hlt

end BDR.Layout
