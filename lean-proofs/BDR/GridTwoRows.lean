import BDR.GridVisits
import BDR.OrderedGrid

/-!
# Two-row exchanges in marked grids

Every other mark gives a boundary of a half-open track. Passing from
half-open tracks to closed windows then leaves a spare column. This
proves the balanced exchange conclusion for log₂ n ≤ T² and reduces the
remaining obstruction to larger inputs.
-/

open Finset
namespace BDR.Sharp

namespace MarkedGrid

variable {n H q r : ℕ} (G : MarkedGrid n H q)

/-- The j-th interval runs from mark 2j up to, but excluding, mark 2j+2. -/
def tracksOfMarks (hr : 2*r < q) : OrderedGrid.Grid n H r where
  lo i j := G.mark i (2*j)
  hi i j := G.mark i (2*j)
  up := G.up
  down := G.down
  pos := G.pos
  track i a hi ha := ⟨G.strict i _ _ hi (by omega) (by omega), G.mark_le i _ hi (by omega)⟩
  ordered i a b hi _ hab hb := by
    rcases hab.eq_or_lt with e|lt
    · rw [e]
    · exact (G.strict i _ _ hi (by omega) (by omega)).le

theorem supply_tracksOfMarks (hr : 2*r < q) : (G.tracksOfMarks hr).Supply := by
  intro i a s hi ha hs hq
  have sub (j : ℕ) (hj : j < H) (V : Finset ℕ) :
      V.filter (fun v => G.mark j (2*a-1) ≤ G.pos j v ∧ G.pos j v ≤ G.mark j (2*(a+s)+1)) ⊆
      (G.tracksOfMarks hr).tokens j (a-2) (s+4) V := by
    intro v hv
    obtain ⟨hm,lo,up⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hm,
      (G.strict j (2*(a-2)) (2*a-1) hj (by omega) (by omega)).le.trans lo,
      lt_of_le_of_lt up (G.strict j _ (2*(a-2+(s+4))) hj (by omega) (by omega))⟩
  have left := (G.supply i (2*a) (2*(a+s)) (by omega) (by omega) (by omega) (by omega)).2
  have right := (G.supply (i+1) (2*a) (2*(a+s)) hi (by omega) (by omega) (by omega)).1
  exact ⟨left.trans (card_le_card (sub (i+1) (by omega) (G.up (i+1)))),
    right.trans (card_le_card (sub (i+1) (by omega) (G.down (i+1))))⟩

private theorem realize_tracksOfMarks {hr : 2*r < q} {i a s g : ℕ}
    (h : (G.tracksOfMarks hr).Earns i a s g) :
    ∃ p, G.Realizes ⟨i,2*a,2*(a+s)⟩ p g := by
  obtain ⟨c,M,x,y,hs,A,_,sum⟩ := h
  have mem (t) (_ : t ∈ A) : x t ∈ G.up i ∧ y t ∈ G.down i ∧
      G.mark i (2*a) ≤ G.pos i (x t) ∧ G.pos i (x t) < G.pos i (y t) ∧
      G.pos i (y t) ≤ G.mark i (2*(a+s)) := by
    obtain ⟨hx,lo,_⟩ := mem_filter.mp (hs.up_mem t)
    obtain ⟨hy,_,up⟩ := mem_filter.mp (hs.down_mem t)
    exact ⟨hx,hy,lo,(hs.gain t).1,up.le⟩
  obtain ⟨p,inside,gain,prof⟩ := GridSelection.forward (G.pos i) (G.up i) (G.down i)
    x y A hs.up_inj hs.down_inj mem (g := g) sum
  exact ⟨p,inside,gain,fun t _ => prof t⟩

/-- When the original ordered-grid dimensions fit, no further
combinatorial assumptions are needed. -/
theorem exchange_of_tracks (hn : 2 ≤ n) (hh : BDR.H n ≤ H) (hq : 2 * BDR.tracks n < q) :
    G.HasExchange := by
  obtain ⟨i,a,s,b,t,g,hi,hs,ht,hb,hba,hq',hg,up,down⟩ :=
    (G.tracksOfMarks hq).equal_gains (G.supply_tracksOfMarks hq) hn hh le_rfl
  apply G.two_visits _ _ _ hg (G.realize_tracksOfMarks up) (G.realize_tracksOfMarks down)
  · unfold GridVisit.Interior
    dsimp
    omega
  · unfold GridVisit.Interior
    dsimp
    omega
  · unfold GridVisit.Edge
    dsimp
    omega

/-- The quadratic logarithm range follows from the preceding two-row theorem. -/
theorem exchange_of_quadratic {T : ℕ} (ht : 3 ≤ T) (hh : T^5 + 2 ≤ H)
    (hq : 2^(3000*T) ≤ q) (hn : Nat.log 2 n ≤ T^2) : G.HasExchange := by
  have hs : BDR.scale n ≤ T + 1 := by
    unfold BDR.scale
    exact Nat.succ_le_succ (by simpa using Nat.sqrt_le_sqrt hn)
  have hh' : BDR.H n ≤ H := by
    have le' : 8*T ≤ T^5 := by
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul_right _ ((show 8 ≤ T^4 by
        exact Nat.le_trans (show 8 ≤ 3^4 by decide) (Nat.pow_le_pow_left ht _)))
    have := BDR.D_le n
    unfold BDR.H
    omega
  have hq' : 2*BDR.tracks n < q := by
    have hp : 2^(9*BDR.scale n + 12 + 1) ≤ 2^(3000*T) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at hp
    have := BDR.tracks_le n
    omega
  have n₂ : 2 ≤ n := by
    have q₂ : 4 ≤ q := (Nat.pow_le_pow_right (n := 2) (i := 2)
      (by decide) (show 2 ≤ 3000*T by omega)).trans hq
    have := G.strict 0 0 1 (by omega) (by omega) (by omega)
    have := G.strict 0 1 2 (by omega) (by omega) (by omega)
    have := G.mark_le 0 2 (by omega) (by omega)
    omega
  exact G.exchange_of_tracks n₂ hh' hq'

end MarkedGrid

/-- T times the grid depth covers the entire integer logarithm. -/
theorem log_le_gridDepth_mul (T n : ℕ) (ht : 0 < T) :
    Nat.log 2 n + 1 ≤ T * gridDepth T n := by
  have bound := Nat.le_pow_clog (Nat.one_lt_pow (Nat.ne_of_gt ht) (by decide : 1 < 2)) n
  rw [← Nat.pow_mul] at bound
  have h := Nat.log_mono_right (b := 2) bound
  rw [Nat.log_pow (by decide)] at h
  unfold gridDepth
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- The remaining range. Even after applying the two-row theorem, the
exclusion of sequences strictly between quadratic and cubic growth
is a separate combinatorial obligation. -/
def NoLargeObstructions : Prop :=
  ¬ ∃ f : ℕ → Obstruction, ∀ k,
    3 ≤ (f k).T ∧ (f k).T^2 < Nat.log 2 (f k).n ∧
    Nat.log 2 (f k).n + 1 ≤ (f k).T^3 ∧
    (k+1) * gridDepth (f k).T (f k).n < (f k).T^2

theorem noGrowingSequence_of_noLargeObstructions (h : NoLargeObstructions) :
    NoGrowingSequence := by
  rintro ⟨f, hf⟩
  apply h
  refine ⟨fun k => f (k+4), fun k => ?_⟩
  let X := f (k+4)
  have depth : 1 ≤ gridDepth X.T X.n := Nat.le_add_right _ _
  have grew : (k+4+1) * gridDepth X.T X.n < X.T^2 := hf (k+4)
  have ht : 3 ≤ X.T := by
    by_contra! lt
    have := Nat.pow_le_pow_left (show X.T ≤ 2 by omega) 2
    have := Nat.le_mul_of_pos_right (k+4+1) depth
    omega
  have lower : X.T^2 < Nat.log 2 X.n := by
    by_contra! hn
    exact X.noExchange (X.grid.exchange_of_quadratic ht le_rfl le_rfl hn)
  have upper : Nat.log 2 X.n + 1 ≤ X.T^3 := by
    have bound : gridDepth X.T X.n ≤ X.T^2 :=
      (Nat.le_mul_of_pos_left _ (by omega : 0 < k+4+1)).trans grew.le
    calc
      _ ≤ X.T * gridDepth X.T X.n := log_le_gridDepth_mul _ _ (by omega)
      _ ≤ X.T * X.T^2 := Nat.mul_le_mul_left _ bound
      _ = X.T^3 := by ring
  exact ⟨ht, lower, upper, lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) grew⟩

theorem balancedGrid_of_noLargeObstructions (h : NoLargeObstructions) :
    BalancedGridLemma :=
  balancedGrid_of_noGrowingSequence (noGrowingSequence_of_noLargeObstructions h)

end BDR.Sharp
