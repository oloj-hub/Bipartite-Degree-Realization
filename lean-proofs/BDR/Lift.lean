import BDR.Contract
import BDR.Project
import BDR.Fill

/-!
# From the expanded layout to all grades

Contract the copies of each grade, then restore the omitted stretches of
the public path. Finally keep the diagonal grade in every bag, including
bags in which the omitted grades appear.
-/

namespace BDR.Layout

open Finset

variable {V W : Type} {k : ℕ}

/-- Each projected edge has a pair of adjacent copies, unless one of
its endpoints is the diagonal grade. -/
private def projected (G : SimpleGraph V) (f : V → W) (t : W) : SimpleGraph W :=
  SimpleGraph.fromRel fun u v => u = t ∨ v = t ∨
    ∃ a b, f a = u ∧ f b = v ∧ G.Adj a b

private theorem projected_adj {G : SimpleGraph V} {f : V → W} {t u v : W} :
    (projected G f t).Adj u v ↔ u ≠ v ∧ (u = t ∨ v = t ∨
      ∃ a b, f a = u ∧ f b = v ∧ G.Adj a b) := by
  rw [projected, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · refine ⟨hne, ?_⟩
      rcases h with h | h | ⟨a,b,ha,hb,hab⟩
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr ⟨b,a,hb,ha,hab.symm⟩)
  · exact fun h => ⟨h.1, Or.inl h.2⟩

/-- Add all edges incident to t by a second application of the
contraction lemma with singleton fibers. -/
private theorem restore_diagonal [Fintype W] {G : SimpleGraph W} (t : W)
    (hw : HasPathwidthAtMost G k) :
    HasPathwidthAtMost (projected G id t) (k+1) := by
  apply hw.contract id t
  · intro v w he _ P _
    change v = w at he
    rw [he]
  · exact fun _ _ h => (projected_adj.mp h).2

variable {E : Type} [Fintype E] {n : ℕ}
  {x y r : E → ℕ} {tag : E → Bool} {X Y : E → Fin (n+1)} {t : Fin (n+1)}

/-- Restore the public edges and all contacts once the represented
grades have been contracted. -/
private theorem fill_contacts
    (hw : HasPathwidthAtMost (projected (expanded x y r) (project X Y r) t) k)
    (ends : ∃ e, X e = Fin.last n ∧ Y e = 0)
    (jump : ∀ a ∈ represented X Y t, ∀ b ∈ represented X Y t,
      a < b → (∀ c ∈ represented X Y t, a < c → c < b → False) →
      (projected (expanded x y r) (project X Y r) t).Adj a b) :
    ∃ G : SimpleGraph (Fin (n+1)), HasPathwidthAtMost G (k+3) ∧
      (∀ i j : Fin (n+1), i.val + 1 = j.val → G.Adj i j) ∧
      (∀ i j, (i = t ∨ j = t ∨ ∃ e, i = X e ∧ j = Y e) → G.Adj i j ∨ i = j) := by
  have hx (e : E) : X e ∈ represented X Y t :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ e)))
  have hy (e : E) : Y e ∈ represented X Y t :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ e)))
  obtain ⟨e, he, he'⟩ := ends
  have h0 : 0 ∈ represented X Y t := he' ▸ hy e
  have hn : Fin.last n ∈ represented X Y t := he ▸ hx e
  let R := fun i j : Fin (n+1) => i.val + 1 = j.val ∨ ∃ a, i = X a ∧ j = Y a
  let H := SimpleGraph.fromRel R
  have hH : HasPathwidthAtMost H (k+2) := by
    apply hw.fill (represented X Y t) h0 hn jump
    intro i j hij
    rcases (SimpleGraph.fromRel_adj R i j).mp hij with
      ⟨hne, (h | ⟨a,rfl,rfl⟩) | (h | ⟨a,rfl,rfl⟩)⟩
    · exact .inr (.inl h)
    · exact .inl ⟨hx a, hy a, projected_adj.mpr
        ⟨hne, .inr (.inr (project_contact x y r X Y a))⟩⟩
    · exact .inr (.inr h)
    · exact .inl ⟨hy a, hx a, (projected_adj.mpr
        ⟨Ne.symm hne, .inr (.inr (project_contact x y r X Y a))⟩).symm⟩
  have keep {i j} (h : H.Adj i j) : (projected H id t).Adj i j :=
    projected_adj.mpr ⟨h.ne, .inr (.inr ⟨i,j,rfl,rfl,h⟩)⟩
  refine ⟨projected H id t, restore_diagonal t hH, ?_, ?_⟩
  · intro i j h
    apply keep
    exact (SimpleGraph.fromRel_adj R i j).mpr ⟨by omega, .inl (.inl h)⟩
  · intro i j h
    by_cases heq : i = j
    · exact .inr heq
    left
    rcases h with h | h | h
    · exact projected_adj.mpr ⟨heq, .inl h⟩
    · exact projected_adj.mpr ⟨heq, .inr (.inl h)⟩
    · exact keep ((SimpleGraph.fromRel_adj R i j).mpr ⟨heq, .inl (.inr h)⟩)

/-- A decomposition of the expanded layout lifts to one on all grades.
It covers the public path, the projected contacts and every edge incident
to the diagonal. The three operations cost one, two and one places. -/
theorem lift_width (hw : HasPathwidthAtMost (expanded x y r) k)
    (ord : Ordered x y tag)
    (mx : ∀ a b, x a < x b → X b ≤ X a)
    (my : ∀ a b, y a < y b → Y a ≤ Y b)
    (split : ∀ e, Y e ≤ t ∧ t ≤ X e)
    (ends : ∃ e, X e = Fin.last n ∧ Y e = 0) :
    ∃ G : SimpleGraph (Fin (n+1)), HasPathwidthAtMost G (k+4) ∧
      (∀ i j : Fin (n+1), i.val + 1 = j.val → G.Adj i j) ∧
      (∀ i j, (i = t ∨ j = t ∨ ∃ e, i = X e ∧ j = Y e) → G.Adj i j ∨ i = j) := by
  have hp : HasPathwidthAtMost (projected (expanded x y r) (project X Y r) t) (k+1) :=
    hw.contract (project X Y r) t (project_fiber r ord mx my split)
      (fun _ _ h => (projected_adj.mp h).2)
  apply fill_contacts hp ends
  intro a ha b hb hab hgap
  exact projected_adj.mpr ⟨hab.ne, project_jump r ord mx my split a ha b hb hab hgap⟩

end BDR.Layout
