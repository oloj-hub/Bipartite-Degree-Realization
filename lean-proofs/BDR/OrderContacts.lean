import BDR.Tracks

/-!
# Ordering the copies of a contact endpoint

On the first path sort by the triple (X, Y, tag), on the second by
(Y, X, tag). Contacts tied in either original coordinate occur in the
same relative order on both paths. Only a pair already crossing before
the split can cross afterwards.
-/

namespace BDR.Layout

open Finset

variable {E : Type} [Fintype E] {X Y : E → ℕ} {tag : E → Bool}

private def precedes (X Y : E → ℕ) (tag : E → Bool) (a b : E) : Prop :=
  X a < X b ∨ X a = X b ∧ (Y a < Y b ∨ Y a = Y b ∧ (tag a).toNat < (tag b).toNat)

private noncomputable def position (X Y : E → ℕ) (tag : E → Bool) (a : E) : ℕ := by
  classical
  exact (univ.filter fun b => precedes X Y tag b a).card

private theorem position_lt {a b : E} :
    position X Y tag a < position X Y tag b ↔ precedes X Y tag a b := by
  classical
  unfold position
  constructor
  · intro h
    by_contra hnot
    refine Nat.not_le.mpr h (card_le_card ?_)
    intro c hc
    obtain ⟨hc, hcb⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨hc, ?_⟩
    unfold precedes at hnot hcb ⊢
    omega
  · intro h
    apply card_lt_card
    constructor
    · intro c hc
      obtain ⟨hc, hca⟩ := mem_filter.mp hc
      refine mem_filter.mpr ⟨hc, ?_⟩
      unfold precedes at h hca ⊢
      omega
    · intro hsub
      have haa := (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ a, h⟩))).2
      unfold precedes at haa
      omega

private theorem position_injective
    (inj : ∀ a b, X a = X b → Y a = Y b → tag a = tag b → a = b) :
    Function.Injective (position X Y tag) := by
  intro a b hab
  have hf : ¬ precedes X Y tag a b := fun h => (Nat.ne_of_lt (position_lt.mpr h)) hab
  have hb : ¬ precedes X Y tag b a := fun h => (Nat.ne_of_lt (position_lt.mpr h)) hab.symm
  unfold precedes at hf hb
  have ht : (tag a).toNat = (tag b).toNat := by omega
  apply inj a b (by omega) (by omega)
  cases ha : tag a <;> cases hb' : tag b <;> simp_all

/-- Splitting each shared endpoint into copies gives two strict orders.
Contacts of a single family are increasing in both, and every crossing
in the split paths was strict in both original coordinates. -/
theorem order_contacts
    (inj : ∀ a b, X a = X b → Y a = Y b → tag a = tag b → a = b)
    (mono : ∀ a b, tag a = tag b → X a < X b → Y a ≤ Y b) :
    ∃ x y, Ordered x y tag ∧ Coordinates x y X Y := by
  have hx := position_injective inj
  have hy : Function.Injective (position Y X tag) :=
    position_injective fun a b he hf => inj a b hf he
  have coords : Coordinates (position X Y tag) (position Y X tag) X Y := by
    constructor
    · intro a b h
      have ha := position_lt.mp h
      unfold precedes at ha
      omega
    · intro a b h
      have ha := position_lt.mp h
      unfold precedes at ha
      omega
    · intro a b h h'
      have ha := position_lt.mp h
      have hb := position_lt.mp h'
      unfold precedes at ha hb
      omega
  refine ⟨_, _, ⟨hx, hy, ?_⟩, coords⟩
  intro a b htag h
  rcases Nat.lt_trichotomy (position Y X tag a) (position Y X tag b) with lt | eq | gt
  · exact lt
  · exact False.elim ((Nat.ne_of_lt h) (congrArg _ (hy eq)))
  · obtain ⟨hX, hY⟩ := coords.cross a b h gt
    exact False.elim (Nat.not_le.mpr hY (mono a b htag hX))

end BDR.Layout
