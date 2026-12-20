import BDR.GridPackets

/-!
# Matching units between visits

The edge multiplicities account for the full gain of each endpoint.
Vertices with zero incident units are omitted from the exchange.
-/

open Finset
namespace BDR.Sharp

namespace MarkedGrid
variable {n H q : ℕ} (G : MarkedGrid n H q)

/-- The visit-balance lemma, allowing zero gains at unused visits. -/
theorem visit_balance {V : Finset GridVisit} {z : GridVisit → GridVisit → ℕ}
    (interior : ∀ w ∈ V, w.Interior H q)
    (sep : ∀ w ∈ V, ∀ v ∈ V, w ≠ v → w.Separated v)
    (allowed : ∀ w ∈ V, ∀ v ∈ V, 0 < z w v → w.Edge v)
    (nonzero : ∃ w ∈ V, ∃ v ∈ V, 0 < z w v)
    (gains : ∀ w ∈ V, ∃ p, G.Realizes w p (incident V z w)) : G.HasExchange := by
  let W := V.filter (fun w => 0 < incident V z w)
  have sub : W ⊆ V := filter_subset _ _
  have le (w v : GridVisit) (hv : v ∈ V) : z w v + z v w ≤ incident V z w :=
    single_le_sum (f := fun u => z w u + z u w) (fun _ _ => Nat.zero_le _) hv
  have ne : W.Nonempty := by
    obtain ⟨w,hw,v,hv,h⟩ := nonzero
    exact ⟨w, mem_filter.mpr ⟨hw, (h.trans_le (Nat.le_add_right _ _)).trans_le (le w v hv)⟩⟩
  have same (w : GridVisit) (hw : w ∈ W) : incident W z w = incident V z w := by
    refine sum_subset sub fun v hv h => ?_
    have hz : ¬0 < incident V z v := fun p => h (mem_filter.mpr ⟨hv,p⟩)
    have := le v w (sub hw)
    omega
  refine ⟨W, z, ne, fun w hw => interior w (sub hw),
    fun w hw v hv => sep w (sub hw) v (sub hv),
    fun w hw v hv => allowed w (sub hw) v (sub hv), ?_⟩
  intro w hw
  rw [same w hw]
  exact ⟨(mem_filter.mp hw).2, gains w (sub hw)⟩

/-- One edge suffices if both endpoints can realize the same positive gain. -/
theorem two_visits {w v : GridVisit} {g : ℕ}
    (hw : w.Interior H q) (hv : v.Interior H q) (he : w.Edge v)
    (hg : 0 < g) (p : ∃ p, G.Realizes w p g) (s : ∃ p, G.Realizes v p g) :
    G.HasExchange := by
  let z (i j : GridVisit) := if i = w ∧ j = v then g else 0
  have ne : w ≠ v := by
    intro h
    have := he.1
    rw [h] at this
    omega
  refine G.visit_balance (V := {w,v}) (z := z) ?_ ?_ ?_ ⟨w, by simp, v, by simp,
    by simp [z, hg]⟩ ?_
  · simp [hw, hv]
  · have hr := he.1
    simp only [mem_insert, mem_singleton, GridVisit.Separated]
    rintro i (rfl|rfl) j (rfl|rfl) h eq <;> first | contradiction | omega
  · intro i _ j _ h
    unfold z at h
    split at h
    · rename_i hij
      rw [hij.1, hij.2]
      exact he
    · omega
  · simp only [mem_insert, mem_singleton]
    rintro i (rfl|rfl)
    · simpa [incident, z, ne, ne.symm] using p
    · simpa [incident, z, ne, ne.symm] using s

end MarkedGrid

/-- A collection of distinct, forward pairs earns their summed gain
with a nondecreasing profile. -/
theorem GridSelection.forward {c : ℕ} (pos : ℕ → ℕ) (U D : Finset ℕ)
    {lo hi g : ℕ} (x y : Fin c → ℕ) (A : Finset (Fin c))
    (hx : Function.Injective x) (hy : Function.Injective y)
    (mem : ∀ i ∈ A, x i ∈ U ∧ y i ∈ D ∧
      lo ≤ pos (x i) ∧ pos (x i) < pos (y i) ∧ pos (y i) ≤ hi)
    (sum : ∑ i ∈ A, (pos (y i) - pos (x i)) = g) :
    ∃ p : GridSelection, p.Inside pos U D lo hi ∧ p.gain pos = g ∧
      ∀ s, 0 ≤ p.profile pos s ∧ p.profile pos s ≤ g := by
  let p : GridSelection := ⟨A.image x, A.image y, by
    rw [card_image_of_injective _ hx, card_image_of_injective _ hy]⟩
  have inside : p.Inside pos U D lo hi := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact (mem i hi).1
    · intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact (mem i hi).2.1
    · intro v hv
      rcases mem_union.mp hv with hx|hy
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        have := mem i hi
        omega
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
        have := mem i hi
        omega
  have gain : p.gain pos = g := by
    simp only [p, GridSelection.gain, sum_image hx.injOn, sum_image hy.injOn]
    rw [← sum_sub_distrib, ← sum, Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    exact (Int.ofNat_sub (mem i hi).2.2.2.1.le).symm
  have mono : Monotone (p.profile pos) := by
    intro s t hst
    simp only [p, GridSelection.profile, sum_image hx.injOn, sum_image hy.injOn,
      ← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    have := mem i hi
    omega
  refine ⟨p, inside, gain, fun s => ⟨?_, ?_⟩⟩
  · rw [← p.profile_zero pos]
    exact mono (Nat.zero_le s)
  · have term : p.profile pos (max s hi) = p.gain pos :=
      p.profile_end pos fun v hv => (inside.2.2 v hv).2.trans (le_max_right _ _)
    rw [← gain, ← term]
    exact mono (le_max_left _ _)

end BDR.Sharp
