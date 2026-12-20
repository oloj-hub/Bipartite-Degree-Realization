import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The congruences tested by the finite rounding criterion -/

namespace BDR.Sharp

variable {U F : Type*}

/-- A phase at each vertex and a real representative on each edge. -/
def GridDual (L R : F → U) (p : U → ℕ) (θ : U → ℝ) (α : F → ℝ) : Prop :=
  (∀ u, ∃ k : ℤ, θ u * p u = k) ∧
  ∀ i, ∃ k : ℤ, α i - (θ (L i) + θ (R i)) = k

/-- An upper bound on the weighted maximum norm. -/
def GridShort (κ : F → ℝ) (Λ : ℝ) (α : F → ℝ) : Prop := ∀ i, κ i * |α i| ≤ Λ

/-- The real target satisfies all short linear combinations of the
vertex congruences, for every representation by vertex phases. -/
def GridCompatible [Fintype U] [Fintype F] (L R : F → U) (p : U → ℕ)
    (κ : F → ℝ) (Λ : ℝ) (ω : F → ℝ) (e : U → ℤ) : Prop :=
  ∀ θ α, GridDual L R p θ α → GridShort κ Λ α →
    ∃ k : ℤ, (∑ i, α i * ω i) - (∑ u, θ u * e u) = k

/-- Both endpoints count each incident edge with the same sign. -/
def gridIncident [Fintype F] [DecidableEq U] (L R : F → U) (z : F → ℤ) (u : U) : ℤ :=
  ∑ i, ((if L i = u then z i else 0) + (if R i = u then z i else 0))

end BDR.Sharp
