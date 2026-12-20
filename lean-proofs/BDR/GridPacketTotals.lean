import BDR.GridPacketSelection
import BDR.GridFailure

/-! # Realizing each ordered difference by signed packet choices -/

namespace BDR.Sharp
open Finset

namespace MarkedGrid.Reversal

theorem support_disjoint {n H q i : ℕ} {G : MarkedGrid n H q} {r s : G.Reversal i}
    (hi : i < H) (hr : r.right < q) (hs : s.right < q)
    (dis : Disjoint r.gapPair s.gapPair) : Disjoint r.support s.support := by
  refine disjoint_left.mpr fun v hv hv' => ?_
  have bad (a b : ℕ) (ha : a ∈ r.gapPair) (hb : b ∈ s.gapPair)
      (pa : G.InGap i a v) (pb : G.InGap i b v) : False := by
    have ea := r.ordered
    have eb := s.ordered
    have ne : a ≠ b := by rintro rfl; exact disjoint_left.mp dis ha hb
    simp only [gapPair, mem_insert, mem_singleton] at ha hb
    unfold InGap at *
    rcases lt_or_gt_of_ne ne with lt|gt
    · have := G.mark_mono hi (show a+1 ≤ b from lt) (by omega)
      omega
    · have := G.mark_mono hi (show b+1 ≤ a from gt) (by omega)
      omega
  rcases r.in_gap _ hv with l | l <;> rcases s.in_gap _ hv' with u | u <;>
    exact bad _ _ (by simp [gapPair]) (by simp [gapPair]) l u

end MarkedGrid.Reversal

namespace Packet

variable {U I : Type*} [DecidableEq U]

def gain [Fintype I] (v : I → U) (c : I → ℤ) (u : U) : ℤ :=
  ∑ t with v t = u, c t

def cost [Fintype I] (v : I → U) (c : I → ℤ) (u : U) : ℝ :=
  ∑ t with v t = u, |(c t : ℝ)|

theorem gain_le_cost [Fintype I] (v : I → U) (c : I → ℤ) (u : U) :
    |(gain v c u : ℝ)| ≤ cost v c u := by
  rw [gain, Int.cast_sum]
  exact abs_sum_le_sum_abs _ _

variable [Fintype U]

theorem alternating [Fintype I] (v : I → U) (c : I → ℤ) (σ : U → ℤ) :
    ∑ u, σ u * gain v c u = ∑ t, σ (v t) * c t := by
  rw [← sum_fiberwise univ v (fun t => σ (v t) * c t)]
  refine sum_congr rfl fun u _ => ?_
  rw [gain, mul_sum]
  exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]

variable {m k T Z : ℕ} {u : Fin m → ℕ} {d : Fin m × Fin k → ℕ}
  {C D₀ X : ℝ} {available : (U → ℤ) → (U → ℝ) → Prop}

/-- Realize both orders of a difference by removing the common prefixes.
The absolute cost on every vertex and the sum of absolute gains over
all vertices are controlled by the total gain of all reserved pairs. -/
theorem Bins.differences (h : Bins T Z u d) (v : Fin m × Fin k → U) (σ : U → ℤ)
    (sign : ∀ u, σ u = 1 ∨ σ u = -1)
    (many : 2100*C^2 < (((k+1)^m : ℕ) : ℝ))
    (small : ((m*k*2^Z : ℕ) : ℝ) ≤ D₀) (bound : D₀ ≤ X)
    (use : ∀ c : Fin m × Fin k → ℤ, (∀ t, c t = 0 ∨ c t = d t ∨ c t = -(d t : ℤ)) →
      available (gain v c) (Packet.cost v c)) : GridDifferences σ C D₀ X available := by
  let f (x : Word m k) := (total d x : ℤ)
  have hi : Function.Injective f := fun x y eq => h.injective (Nat.cast_injective eq)
  have size (x : Word m k) : 0 ≤ (f x : ℝ) ∧ (f x : ℝ) ≤ D₀ := by
    have hx : total d x ≤ m*k*2^Z := h.bound (mem_image_of_mem _ (mem_univ x))
    simp only [f, Int.cast_natCast]
    exact ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr hx).trans small⟩
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hi, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    exact many
  · intro a ha b hb
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    have := size x
    have := size y
    rw [abs_le]
    constructor <;> linarith
  intro a ha b hb
  obtain ⟨x, _, rfl⟩ := mem_image.mp ha
  obtain ⟨y, _, rfl⟩ := mem_image.mp hb
  let c (t : Fin m × Fin k) := σ (v t) * ((term d x t : ℤ) - term d y t)
  have ok (t) : c t = 0 ∨ c t = d t ∨ c t = -(d t : ℤ) := by
    rcases sign (v t) with he|he <;> simp only [c, he, term] <;>
      split <;> split <;> simp
  have paid : ∑ w, Packet.cost v c w ≤ X := by
    unfold Packet.cost
    rw [sum_fiberwise]
    calc
      _ ≤ ∑ t, (d t : ℝ) := by
        refine sum_le_sum fun t _ => ?_
        rcases ok t with e|e|e <;> simp [e]
      _ ≤ _ := by
        rw [← Nat.cast_sum]
        exact (Nat.cast_le.mpr h.cost).trans (small.trans bound)
  refine ⟨gain v c, Packet.cost v c, use c ok, ?_, ?_, ?_⟩
  · rw [alternating]
    simp only [f, total, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rcases sign (v t) with e | e <;> simp [c, e]
  · exact (sum_le_sum (fun w _ => gain_le_cost v c w)).trans paid
  · intro w
    exact (single_le_sum (f := Packet.cost v c) (fun i _ =>
      sum_nonneg (fun _ _ => abs_nonneg _)) (mem_univ w)).trans paid

end Packet
end BDR.Sharp
