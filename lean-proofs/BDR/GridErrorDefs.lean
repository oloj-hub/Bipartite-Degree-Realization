import BDR.GridPhases
import BDR.GridPhaseData

/-! A budget for signed errors. A pair of entries consumes only their
two individual budgets, so the same bound works for every disjoint pairing. -/

namespace BDR.Sharp
open Finset

structure GridSmallErrors {I U : Type*} (v : I → U) (a : I → ℤ) (σ : U → ℤ)
    (X₀ : ℝ) (s : Finset I) (α : ℝ) (w : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  total : ∑ i ∈ s, w i ≤ 100
  single : ∀ i ∈ s, 0 < |(a i : ℝ)| → |(a i : ℝ)| ≤ X₀ →
    ∃ r : ℝ, Whole (α * a i - r) ∧ (σ (v i) : ℝ) * r < 0 ∧ |r| ≤ w i
  pair : ∀ i ∈ s, ∀ j ∈ s, v i = v j →
    0 < |(a i : ℝ) - a j| → |(a i : ℝ) - a j| ≤ X₀ →
    ∃ r : ℝ, Whole (α * ((a i : ℝ) - a j) - r) ∧ |r| ≤ w i + w j

/-- The smaller forbidden phase threshold used for at most R^45 entries,
each of size at most P/R^400. -/
def SmallForbidden {ι : Type*} (I : Finset ι) (bad : ι → Finset ι)
    (res : ι → ℤ) (β : ι → ℝ) (R g : ℕ) (a : ι → ℤ) (P : ℝ) : Prop :=
  ∀ J ⊆ I, Free bad J → J.card ≤ R^45 → (∀ i ∈ J, |(a i : ℝ)| ≤ P/(R : ℝ)^400) →
    (g : ℤ) ∣ ∑ i ∈ J, res i → ∀ η : ℝ, Whole (η - ∑ i ∈ J, β i) →
      100 * (R : ℝ)^28 / P ≤ η → η ≤ 1/(64*(R : ℝ)) → False

end BDR.Sharp
