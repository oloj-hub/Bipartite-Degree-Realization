import BDR.NoGrid
import BDR.Occurrences
import BDR.Turns
import BDR.TrackGrid
import BDR.Groups
import BDR.Local
import BDR.TimeOrder
import BDR.Sweep

/-!
# Excluding ordered grids and sweeping the expanded graph

A maximizing split admits no large ordered grid. The first contact family
determines whether to apply the exchange directly or to the transposed
path. In the remaining case we can sweep the expanded graph.
-/

namespace BDR.Layout
open Exchange

variable {n : ℕ} {M : ℤ} {d : Fin n → ℕ} {s : Finset (Fin n)} {t : Grade n}

theorem Turn.no_tracks (hn : 2 ≤ n) (hd : ∀ v, d v < n)
    (hm : Maximizing n M (s.val.map d) (sᶜ.val.map d))
    (hs : ∀ e : Turn n (rankSlack d s) t, low e ≤ t ∧ t ≤ high e)
    (A : Tracks X Y (@tag n (rankSlack d s) t) (H n) (tracks n)) : False := by
  have sep := separate hn hs
  have input := extendGrades_le d fun i => (hd i).le
  have hc := A.contacts n (GreedyContact n (rankSlack d s)) contact
  cases hf : A.family
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hc
    have C := A.contactData (extendGrades d) (occurrences sᶜ) (occurrences s) sep
      fun v _ => input v
    exact C.no_grid_transpose hd hm (occurrences_map d _) (occurrences_map d _) hc hn le_rfl le_rfl
  · simp only [hf, ↓reduceIte] at hc
    have C := A.contactData (extendGrades d) (occurrences s) (occurrences sᶜ) sep
      fun v _ => input v
    exact C.no_grid hd hm (occurrences_map d _) (occurrences_map d _) hc hn le_rfl le_rfl

/-- The sweep applies whenever the ordered contacts have no large grid. -/
theorem expanded_width {E : Type} [Fintype E] {x y X Y : E → ℕ} {tag : E → Bool}
    (ord : Ordered x y tag) (coords : Coordinates x y X Y)
    (noTracks : Tracks X Y tag (H n) (tracks n) → False) :
    ∃ r, HasPathwidthAtMost (expanded x y r) (90 * H n * (tracks n + 2)) := by
  obtain ⟨r,hr,dx,dy⟩ := ord.rows_dense
  obtain ⟨time,ht⟩ := hr.times ord
  refine ⟨r, ?_⟩
  rcases few_or_many r time (H n) (tracks n) with few | many
  · exact sweep (by unfold H; omega) (by unfold tracks; omega) ht.inj
      (expanded_local ord hr ht dx dy) few
  · exact (noTracks (extract_tracks ord hr ht coords many).some).elim

end BDR.Layout
