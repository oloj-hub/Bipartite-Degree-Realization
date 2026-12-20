import BDR.GridErrorDefs
import BDR.GridExchange

/-!
# Forbidden intervals for independent selections

The total cost bound covers the first interval, regardless of the
number of selected entries. For short lists of small entries we bound
the cost directly and can use the smaller phase threshold of Lemma C.
-/

namespace BDR.Sharp

open Finset

variable {U F ι : Type*} [Fintype U] [Fintype F] [DecidableEq U]
  {L R : F → U} {p : U → ℕ} {κ : F → ℝ} {σ : U → ℤ}
  {B : ℕ} {C P Q D₀ : ℝ} {o w : U} {θ : U → ℝ}
  {available : (U → ℤ) → (U → ℝ) → Prop}
  {I : Finset ι} {bad : ι → Finset ι} {v : ι → U} {a : ι → ℤ}

private theorem phase_cost {x η k : ℝ} (hx : 64 ≤ x) (hk : 0 ≤ k)
    (hη : 1/x^40 ≤ η) :
    k / x^200 ≤ η * k / (10^4 * x) := by
  have xp : 0 < x := by linarith
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hη hk) (by positivity : 0 ≤ 10^4*x))
  have hb : (10:ℝ)^4 ≤ x^159 := by
    exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) (by linarith : (10:ℝ) ≤ x) 4).trans
      (pow_le_pow_right₀ (by linarith) (by decide))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hb hk]

private theorem small_cost {x η k : ℝ} (hx : 64 ≤ x) (hp : 0 < P)
    (hk : P^2 ≤ x*k) (hη : 100*x^28/P ≤ η) :
    P ≤ η * k / (10^4 * x) := by
  have xp : 0 < x := by linarith
  have kp : 0 < k := pos_of_mul_pos_right ((sq_pos_of_pos hp).trans_le hk) xp.le
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hη kp.le) (by positivity : 0 ≤ 10^4*x))
  have h2 : (100:ℝ) ≤ x^26 := by
    exact (show 100 ≤ x^2 by nlinarith).trans (pow_le_pow_right₀ (by linarith) (by decide))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ x*k by positivity)]

omit [Fintype F] in
private theorem entry_totals (J : Finset ι) (v : ι → U) (a : ι → ℤ)
    (σ : U → ℤ) (θ : U → ℝ) :
    (∑ u, σ u * (∑ i ∈ J with v i = u, a i)) = (∑ i ∈ J, σ (v i) * a i) ∧
    (∑ u, θ u * ((∑ i ∈ J with v i = u, a i : ℤ) : ℝ)) =
      (∑ i ∈ J, θ (v i) * a i) := by
  constructor <;> simp only [Int.cast_sum, sum_filter, Finset.mul_sum, mul_ite, mul_zero] <;>
    rw [sum_comm] <;> simp

/-- Both phase exclusions follow from the obstruction in Lemma C. -/
theorem GridFailure.forbidden {d : F}
    (fail : GridFailure L R p κ σ B C P Q D₀ o w available θ)
    (T : GridTreeData L R p κ B P d σ) (hC : 0 < C) (hCB : C ≤ B)
    (hav : ∀ J ⊆ I, Free bad J → available
      (fun u => ∑ i ∈ J with v i = u, a i) (fun u => ∑ i ∈ J with v i = u, |(a i : ℝ)|))
    (hcost : ∀ u, ∃ i, (L i = u ∨ R i = u) ∧
      (∑ j ∈ I with v j = u, |(a j : ℝ)|) ≤ κ i / (B:ℝ)^200) :
    PhaseForbidden I bad (fun i => σ (v i) * a i) (fun i => θ (v i) * a i) B (univ.gcd p) ∧
    SmallForbidden I bad (fun i => σ (v i) * a i) (fun i => θ (v i) * a i) B (univ.gcd p) a P := by
  have hb := T.big
  have hp := T.pos
  have h1 : (1:ℝ) ≤ B := by linarith
  have hu : 1/(64*(B:ℝ)) ≤ 1/(64*C) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  constructor
  · intro J hJ free div η tar lo hi
    obtain ⟨res,ph⟩ := entry_totals J v a σ θ
    apply fail.blocked _ _ (hav J hJ free) (by rw [res]; exact div) η (by rw [ph]; exact tar)
    · apply le_trans _ lo
      have hn : (100:ℝ) ≤ (B:ℝ)^32 :=
        (show 100 ≤ (B:ℝ)^2 by nlinarith).trans (pow_le_pow_right₀ h1 (by decide))
      rw [div_le_div_iff₀ hp (by positivity)]
      nlinarith [T.ha, mul_le_mul_of_nonneg_right hn (show 0 ≤ (B:ℝ)^68 by positivity)]
    · exact hi.trans ((one_div_le_one_div_of_le (by positivity)
        (show 64*(B:ℝ) ≤ (B:ℝ)^2 by nlinarith)).trans hu)
    · intro u _
      obtain ⟨i,hi,hbnd⟩ := hcost u
      refine ⟨i,hi,?_⟩
      apply le_trans _ (hbnd.trans (phase_cost hb (T.cap_pos i).le lo))
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hJ) (fun _ _ _ => abs_nonneg _)
  · intro J hJ free count small div η tar lo hi
    obtain ⟨res,ph⟩ := entry_totals J v a σ θ
    apply fail.blocked _ _ (hav J hJ free) (by rw [res]; exact div) η
      (by rw [ph]; exact tar) lo (hi.trans hu)
    intro u _
    obtain ⟨i,inc,_⟩ := hcost u
    refine ⟨i,inc,?_⟩
    apply le_trans _ (small_cost hb hp (T.hcap i) lo)
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ J) (fun _ _ _ => abs_nonneg _)).trans
    apply (sum_le_card_nsmul _ _ _ small).trans
    rw [nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm P]
    apply mul_le_mul_of_nonneg_right _ hp.le
    exact (show (J.card:ℝ) ≤ (B:ℝ)^45 by exact_mod_cast count).trans
      (pow_le_pow_right₀ h1 (by decide))

end BDR.Sharp
