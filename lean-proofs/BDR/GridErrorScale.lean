import BDR.GridForbidden
import BDR.GridErrors

/-! # Strict signs and the common phase at the anchor -/


namespace BDR.Sharp

open Finset

variable {U F ι : Type*} [Fintype U] [Fintype F] [DecidableEq U]
  {L R : F → U} {p : U → ℕ} {κ : F → ℝ} {σ : U → ℤ}
  {B : ℕ} {C P Q D₀ : ℝ} {o w : U} {θ : U → ℝ}
  {available : (U → ℤ) → (U → ℝ) → Prop}
  {I : Finset ι} {bad : ι → Finset ι} {v : ι → U} {a : ι → ℤ}

omit [DecidableEq U] in
theorem GridFailure.errorScale {d : F}
    (fail : GridFailure L R p κ σ B C P Q D₀ o w available θ)
    (T : GridTreeData L R p κ B P d σ) (hC : 0 < C) (hCB : C ≤ B)
    (hp : (p o : ℝ) = P) :
    ErrorScale B (univ.gcd p) P (σ o * θ o) σ θ := by
  have h := T.toTreeSpan.gcd_bound
  refine ⟨by exact_mod_cast T.big, h.1, by exact_mod_cast h.2, T.pos,
    hp ▸ Whole.ofNat (p o), fail.upper, ?_, T.sg, ?_⟩
  · intro n hn hw
    exact (div_le_div_of_nonneg_left T.pos.le (by positivity)
      (show 16*C ≤ 16*(B:ℝ) by linarith)).trans (fail.lower n hn hw)
  · intro u
    obtain ⟨z,hz⟩ := fail.close u
    exact ⟨z,hz.le⟩

/-- Strict signs using a supplied finite approximation. -/
theorem GridFailure.strict_signs_of_approx {d : F}
    (fail : GridFailure L R p κ σ B C P Q D₀ o w available θ)
    (T : GridTreeData L R p κ B P d σ) (hC : 0 < C) (hCB : C ≤ B)
    (hp : (p o : ℝ) = P)
    (hav : ∀ J ⊆ I, Free bad J → available
      (fun u => ∑ i ∈ J with v i = u, a i) (fun u => ∑ i ∈ J with v i = u, |(a i : ℝ)|))
    (hcost : ∀ u, ∃ i, (L i = u ∨ R i = u) ∧
      (∑ j ∈ I with v j = u, |(a j : ℝ)|) ≤ κ i / (B:ℝ)^200)
    (self : ∀ i, i ∈ bad i) (symm : ∀ i j, i ∈ bad j → j ∈ bad i)
    (bound : ∀ i, (bad i).card ≤ 21)
    (D : PhaseApprox I bad (fun i => σ (v i) * a i)
      (fun i => θ (v i) * a i) B (univ.gcd p)) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ℓ ≤ B^5 ∧ ∃ h : ℤ, ∃ s ⊆ I, I.card ≤ s.card + B^130 ∧
      ∃ wt : ι → ℝ, GridSmallErrors v a σ (P/(B:ℝ)^400) s
        (ℓ * (σ o * θ o) - h/(univ.gcd p : ℕ)) wt := by
  have scale := fail.errorScale T hC hCB hp
  obtain ⟨no,small⟩ := fail.forbidden T hC hCB hav hcost
  obtain ⟨s,_,wt,sub,size,_,rfl,errors⟩ :=
    grid_small_errors scale self symm bound no small D
  exact ⟨D.ℓ,D.pos,D.bound,D.h,s,sub,size,wt,errors⟩

end BDR.Sharp
