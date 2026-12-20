import BDR.BlockLabel
import BDR.BlockSound
import BDR.BlockFits
import BDR.BlockTracks
import BDR.GridTwoRows

/-!
# Correctness of the block search

Try every number of blocks between one and n+1. The endpoints and
allocations are labels in the table, so the partition itself is never
enumerated in advance. Soundness holds for every capacity. Only completeness
at the reduced capacity uses a bound on marked grids.
-/
namespace BDR.Sharp
open Finset
variable {n C k : ℕ} {d : Fin n → ℕ}

def Accept (d : Fin n → ℕ) (k : ℕ) : Prop :=
  (∀ v, d v < n) ∧ ∃ m ≤ n, (blockTests d m).Accept k

theorem Accept.sound (h : Accept d k) : Realizable d := by
  obtain ⟨hd,m,_,ha⟩ := h
  obtain ⟨f,hf⟩ := (blockTests d m).valid_of_accept ha
  exact block_sound hd hf

private theorem single {s : Finset (Fin n)} (hs : Canonical d s) (i : Grade n) :
    Listed d (vertices d i i) (s ∩ vertices d i i) := by
  apply hs.listed_of_constant
  intro v hv w hw
  have := (mem_filter.mp hv).2
  have := (mem_filter.mp hw).2
  omega

/-- The unrestricted search always decides the problem, including n = 0 and n = 1. -/
theorem full_decision_iff (d : Fin n → ℕ) : Accept d n ↔ Realizable d := by
  refine ⟨Accept.sound, fun h => ?_⟩
  obtain ⟨s,M,hs,hm⟩ := exists_canonical_maximizing h
  refine ⟨h.degree_lt,n,le_rfl,(blockTests d n).accept_of_fits ?_⟩
  apply block_fits_full (b := id) (l := id) (u := id) h.degree_lt hm le_rfl
    monotone_id Function.surjective_id _ (single hs)
  intro i y
  exact ⟨fun e => ⟨e.ge,e.le⟩,fun h => le_antisymm h.2 h.1⟩

/-- Exact dimensions suffice. This is the only combinatorial input
needed from the balanced-grid lemma for an instance of size n. -/
theorem decision_of_grid (d : Fin n → ℕ)
    (grid : ∀ K : MarkedGrid n (H C n) (q C n), K.HasExchange) :
    Accept d (capacity C n) ↔ Realizable d := by
  by_cases hn : 2 ≤ n
  · refine ⟨Accept.sound, fun h => ?_⟩
    obtain ⟨s,M,hs,hm⟩ := exists_canonical_maximizing h
    obtain ⟨t,sep⟩ := GreedyContact.separator n (rankSlack d s)
    let good (l u : Grade n) := ¬ HasSmallPacket d (vertices d l u) (s ∩ vertices d l u)
    obtain ⟨m,ms,b,l,u,hb,onto,hf,_,_,clean,adj⟩ :=
      block_partition t good (fun i => (single hs i).2.2)
    refine ⟨h.degree_lt,m,ms,(blockTests d m).accept_of_fits ?_⟩
    refine block_fits h.degree_lt hm ms hb onto hf
      (fun i => hs.listed_of_no_packet (clean i)) sep ?_
    exact block_no_tracks hn h.degree_lt hm hb onto sep hf
      (fun i j a e f => not_not.mp (adj i j a e f)) grid
  · have small : capacity C n = n := min_eq_left (by omega)
    rw [small]
    exact full_decision_iff d

/-- Unconditional correctness in the range covered by the two-row argument. -/
theorem decision_of_quadratic (d : Fin n → ℕ) (ht : 3 ≤ T C n)
    (hn : Nat.log 2 n ≤ T C n ^ 2) :
    Accept d (capacity C n) ↔ Realizable d :=
  decision_of_grid d fun K => K.exchange_of_quadratic ht le_rfl le_rfl hn

/-- Choose one constant for all input sizes. -/
theorem uniform_decision (grid : BalancedGridLemma) :
    ∃ C : ℕ, ∀ {n : ℕ} (d : Fin n → ℕ), Accept d (capacity C n) ↔ Realizable d := by
  obtain ⟨T₀,a,_,ok⟩ := grid
  let c := max a T₀
  refine ⟨c,?_⟩
  intro n d
  obtain ⟨h₀,ha⟩ := parameters (C := c)
    ((le_max_left a T₀).trans (Nat.le_pow (by decide))) (le_max_right a T₀) n
  exact decision_of_grid d (ok (T c n) n (H c n) (q c n) h₀ le_rfl le_rfl ha)

end BDR.Sharp
