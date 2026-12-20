import BDR.GridCosts

/-! # Available corrections and the obstruction to an integer exchange -/

namespace BDR.Sharp

open Finset

variable {U F : Type*} [Fintype U]

/-- At the chosen vertex there is a sequence of either sign.
All subsequences, including the empty subsequence, are available. -/
def GridSequences [DecidableEq U] (σ : U → ℤ) (v : U) (B D₀ X : ℝ)
    (available : (U → ℤ) → (U → ℝ) → Prop) : Prop :=
  ∀ τ : ℤ, τ = 1 ∨ τ = -1 →
    ∃ (n : ℕ) (a : Fin n → ℕ), B^40 * D₀ ≤ (n : ℝ) ∧
      (∀ i, 0 < a i ∧ (a i : ℝ) ≤ X) ∧ ∀ s : Finset (Fin n),
      let E := ∑ i ∈ s, a i
      available (fun u => if u = v then σ v * τ * E else 0)
        (fun u => if u = v then E else 0)

/-- Many distinct totals with a bounded correction for each ordered difference. -/
def GridDifferences (σ : U → ℤ) (C D₀ X : ℝ)
    (available : (U → ℤ) → (U → ℝ) → Prop) : Prop :=
  ∃ S : Finset ℤ, 2100*C^2 < (S.card : ℝ) ∧
    (∀ a ∈ S, ∀ b ∈ S, |(a : ℝ) - b| ≤ D₀) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∃ (e : U → ℤ) (cost : U → ℝ), available e cost ∧
      (∑ u, σ u * e u) = a-b ∧ (∑ u, |(e u : ℝ)|) ≤ X ∧ ∀ u, cost u ≤ X

/-- Rational phase obstruction in the absence of an integer exchange.
The last field uses an arbitrary real representative in the required
positive interval, which automatically selects the fractional part. -/
structure GridFailure (L R : F → U) (p : U → ℕ) (κ : F → ℝ) (σ : U → ℤ)
    (B C P Q D₀ : ℝ) (o v : U) (available : (U → ℤ) → (U → ℝ) → Prop)
    (θ : U → ℝ) : Prop where
  gcd : ((univ.gcd p : ℕ) : ℝ) < C
  phase : ∀ u, Whole (θ u * p u)
  close : ∀ u, ∃ z : ℤ, |σ u * θ u - σ o * θ o - z| < 16*B/P^2
  upper : Whole (P * (σ o * θ o))
  lower : ∀ n : ℕ, 0 < n → Whole ((n : ℝ) * (σ o * θ o)) → P/(16*C) ≤ n
  excluded : ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ B*D₀ → ∀ z : ℤ,
    1/(2*Q) ≤ |(r : ℝ) * (σ v * θ v) - z| →
      |(r : ℝ) * (σ v * θ v) - z| ≤ B^32/P → False
  blocked : ∀ (e : U → ℤ) (b : U → ℝ), available e b →
    ((univ.gcd p : ℕ) : ℤ) ∣ ∑ u, σ u * e u →
    ∀ η : ℝ, Whole (η - ∑ u, θ u * e u) → 100 * B^28/P ≤ η →
      η ≤ 1/(64*C) → GridCost L R κ B η b → False

end BDR.Sharp
