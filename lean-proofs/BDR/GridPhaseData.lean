import BDR.GridPhases

/-! # Conflicting entries and finite approximations to their phases -/

namespace BDR.Sharp
open Finset

variable {ι : Type*}

/-- The closed neighborhood of an entry includes the entry itself. -/
def Free (bad : ι → Finset ι) (J : Finset ι) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, i ≠ j → i ∉ bad j

/-- No independent selection with residue zero hits the forbidden interval. -/
def PhaseForbidden (I : Finset ι) (bad : ι → Finset ι)
    (res : ι → ℤ) (β : ι → ℝ) (R g : ℕ) : Prop :=
  ∀ J ⊆ I, Free bad J → (g : ℤ) ∣ ∑ i ∈ J, res i →
    ∀ η : ℝ, Whole (η - ∑ i ∈ J, β i) →
      1/(R : ℝ)^40 ≤ η → η ≤ 1/(R : ℝ)^2 → False

/-- On the surviving entries we have a common multiplier and a common
residue correction. Reservations permit phase completion and zero-sum
deletion without assuming that conflicting entries can coexist. -/
structure PhaseApprox (I : Finset ι) (bad : ι → Finset ι)
    (res : ι → ℤ) (β : ι → ℝ) (R g : ℕ) where
  keep : Finset ι
  sub : keep ⊆ I
  discards : I.card ≤ keep.card + R^122
  ℓ : ℕ
  pos : 0 < ℓ
  bound : ℓ ≤ R^5
  h : ℤ
  ρ : ι → ℝ
  approx : ∀ i ∈ keep, Whole (ρ i - (ℓ * β i - h * (res i : ℝ) / g))
  small : ∀ i ∈ keep, |ρ i| ≤ 2/(R : ℝ)^15
  reserve : ∀ J ⊆ keep, Free bad J → ∀ t : ℤ, ∃ K ⊆ I, Free bad K ∧
    (g : ℤ) ∣ ∑ i ∈ K, res i ∧
    ∃ z : ℤ, |(∑ i ∈ K, β i) - ((∑ i ∈ J, ρ i) + t)/ℓ - z| ≤ 2/(R : ℝ)^15
  zero : ∀ J ⊆ keep, ∃ K ⊆ J, J.card ≤ K.card + R^5 ∧
    (g : ℤ) ∣ ∑ i ∈ K, res i ∧ Whole ((∑ i ∈ K, β i) - (∑ i ∈ K, ρ i)/ℓ)

end BDR.Sharp
