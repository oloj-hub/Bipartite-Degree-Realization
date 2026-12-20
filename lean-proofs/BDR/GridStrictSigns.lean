import BDR.GridErrorScale
import BDR.GridReserves

/-! # One choice of strict signs for both individual entries and pairs -/



namespace BDR.Sharp

open Finset

variable {U F ι : Type*} [Fintype U] [Fintype F] [DecidableEq U]
  {L R : F → U} {p : U → ℕ} {κ : F → ℝ} {σ : U → ℤ}
  {B : ℕ} {C P Q D₀ : ℝ} {o w : U} {θ : U → ℝ}
  {available : (U → ℤ) → (U → ℝ) → Prop}
  {I : Finset ι} {bad : ι → Finset ι} {v : ι → U} {a : ι → ℤ}


/-- The same multiplier and the same discarded entries work for all
small entries and for every disjoint collection of small differences
between entries assigned to the same vertex. -/
theorem GridFailure.strict_signs {d : F}
    (fail : GridFailure L R p κ σ B C P Q D₀ o w available θ)
    (T : GridTreeData L R p κ B P d σ) (hC : 0 < C) (hCB : C ≤ B)
    (hp : (p o : ℝ) = P)
    (hav : ∀ J ⊆ I, Free bad J → available
      (fun u => ∑ i ∈ J with v i = u, a i) (fun u => ∑ i ∈ J with v i = u, |(a i : ℝ)|))
    (hcost : ∀ u, ∃ i, (L i = u ∨ R i = u) ∧
      (∑ j ∈ I with v j = u, |(a j : ℝ)|) ≤ κ i / (B:ℝ)^200)
    (self : ∀ i, i ∈ bad i) (symm : ∀ i j, i ∈ bad j → j ∈ bad i)
    (bound : ∀ i, (bad i).card ≤ 21) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ℓ ≤ B^5 ∧ ∃ h : ℤ, ∃ s ⊆ I, I.card ≤ s.card + B^130 ∧
      ∃ wt : ι → ℝ, GridSmallErrors v a σ (P/(B:ℝ)^400) s
        (ℓ * (σ o * θ o) - h/(univ.gcd p : ℕ)) wt := by
  have scale := fail.errorScale T hC hCB hp
  obtain ⟨no,_⟩ := fail.forbidden T hC hCB hav hcost
  obtain ⟨D⟩ := no.approximation scale.big scale.gp scale.gb bound symm self
  exact fail.strict_signs_of_approx T hC hCB hp hav hcost self symm bound D

end BDR.Sharp
