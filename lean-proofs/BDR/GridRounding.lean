import BDR.GridRoundingDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite Fourier rounding on the edges

The proof does not need acyclicity. We sum the congruence characters
over all choices of integer perturbations in the box. If no choice
works then every inner sum over frequencies is zero. Switching the
order of summation gives a positive real part, a contradiction.
The sums are unnormalized, so the comparison is with the zero
frequency's full contribution.
-/

open Finset Real
open scoped ComplexConjugate
namespace BDR.Sharp
namespace Rounding
noncomputable section
variable {U F : Type*} [Fintype U] [Fintype F]

/-- Standard additive character of the real line modulo one. -/
def χ (t : ℝ) : ℂ := Complex.exp (((t * (2 * π) : ℝ) : ℂ) * Complex.I)

@[simp] theorem χ_zero : χ 0 = 1 := by simp [χ]

@[simp] theorem norm_χ (t : ℝ) : ‖χ t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem χ_add (x y : ℝ) : χ (x + y) = χ x * χ y := by
  simp [χ, add_mul, Complex.exp_add]

theorem χ_neg (x : ℝ) : χ (-x) = conj (χ x) := by
  simp [χ, ← Complex.exp_conj, map_ofNat]

theorem χ_sub (x y : ℝ) : χ (x - y) = χ x * conj (χ y) := by
  rw [sub_eq_add_neg, χ_add, χ_neg]

theorem χ_sum {I : Type*} [Fintype I] (f : I → ℝ) : χ (∑ i, f i) = ∏ i, χ (f i) := by
  simp only [χ, Finset.sum_mul, Complex.ofReal_sum, Complex.exp_sum]

theorem χ_eq_one_iff (x : ℝ) : χ x = 1 ↔ ∃ m : ℤ, x = m := by
  unfold χ
  rw [Complex.exp_eq_one_iff]
  have hc : (2 * (π : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [mul_assoc] at hc
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc, mul_left_inj' hc]
  norm_cast

theorem χ_congr {x y : ℝ} (h : ∃ m : ℤ, x - y = m) : χ x = χ y := by
  simpa [χ_add, (χ_eq_one_iff _).mpr h] using χ_add (x-y) y

theorem χ_nat_mul (x : ℝ) (j : ℕ) : χ (j * x) = χ x ^ j := by
  simp only [χ, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

theorem χ_re_nonneg {x : ℝ} (h : |x| ≤ 1 / 4) : 0 ≤ (χ x).re := by
  unfold χ
  rw [Complex.exp_ofReal_mul_I_re]
  apply Real.cos_nonneg_of_mem_Icc
  rw [abs_le] at h
  constructor <;> nlinarith [Real.pi_pos]

/-- Unnormalized sum for a uniform choice of an integer in [0,l). -/
def wave (l : ℕ) (x : ℝ) : ℂ := ∑ j : Fin l, χ (j.val * x)

@[simp] theorem wave_zero (l : ℕ) : wave l 0 = (l : ℂ) := by simp [wave]

theorem wave_geom (l : ℕ) (x : ℝ) : wave l x * (χ x - 1) = χ x ^ l - 1 := by
  simp only [wave, χ_nat_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => χ x ^ j)]
  exact geom_sum_mul _ _

theorem wave_vanish {l : ℕ} (hl : 0 < l) {a : ℤ} (ha : ¬ (l : ℤ) ∣ a) :
    wave l (a / l) = 0 := by
  have h₀ : (l : ℝ) ≠ 0 := by positivity
  have h := wave_geom l (a / l)
  rw [← χ_nat_mul, mul_div_cancel₀ _ h₀, (χ_eq_one_iff _).mpr ⟨a,rfl⟩, sub_self] at h
  refine (mul_eq_zero.mp h).resolve_right ?_
  intro he
  obtain ⟨m, hm⟩ := (χ_eq_one_iff _).mp (sub_eq_zero.mp he)
  apply ha
  refine ⟨m, ?_⟩
  rw [div_eq_iff h₀, mul_comm] at hm
  exact_mod_cast hm

theorem wave_le (l : ℕ) (x : ℝ) : ‖wave l x‖ ≤ (l : ℝ) := by
  apply (norm_sum_le _ _).trans
  simp

theorem wave_small {l : ℕ} {x : ℝ} (hx : |x| ≤ 1 / 2) (hl : 1 ≤ l * |x|) :
    ‖wave l x‖ ≤ (l : ℝ) / 2 := by
  have hb : 4 * |x| ≤ ‖χ x - 1‖ := by
    unfold χ
    rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
      show x * (2 * π) / 2 = x * π by ring, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hs := Real.mul_abs_le_abs_sin (x := x * π) (by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      linarith [mul_le_mul_of_nonneg_right hx Real.pi_pos.le])
    rw [abs_mul, abs_of_pos Real.pi_pos, mul_comm |x|, ← mul_assoc,
      div_mul_cancel₀ _ Real.pi_ne_zero] at hs
    linarith
  have hw : ‖wave l x‖ * ‖χ x - 1‖ ≤ 2 := by
    rw [← norm_mul, wave_geom]
    apply (norm_sub_le _ _).trans
    simp [norm_pow]
    norm_num
  have hx' : 0 < |x| := pos_of_mul_pos_right (by linarith : (0:ℝ) < l * |x|) (by positivity)
  apply le_of_mul_le_mul_right _ hx'
  linarith [mul_le_mul_of_nonneg_left hb (norm_nonneg (wave l x))]

/-- One independent draw on every edge in each of q repetitions. -/
abbrev Draws (l : F → ℕ) (q : ℕ) := Fin q → ∀ i, Fin (l i)

variable {l : F → ℕ} {q : ℕ}

def noise (t : Draws l q) (i : F) : ℤ := ∑ a, ((t a i).val : ℤ)

omit [Fintype F] in
theorem noise_bound (t : Draws l q) (i : F) : 0 ≤ noise t i ∧ (noise t i : ℝ) ≤ q * l i := by
  constructor
  · exact sum_nonneg fun _ _ => by positivity
  · simp only [noise, Int.cast_sum, Int.cast_natCast]
    have h := sum_le_card_nsmul (univ : Finset (Fin q)) (fun a => ((t a i).val : ℝ))
      (l i) (fun a _ => by exact_mod_cast (t a i).isLt.le)
    simpa [nsmul_eq_mul] using h

/-- We use unnormalized finite sums. At the trivial character,
the factor is the number of possible draws. -/
def kernel (l : F → ℕ) (q : ℕ) (α : F → ℝ) : ℂ :=
  (∏ i, wave (l i) (α i)) ^ q

theorem kernel_sum [DecidableEq F] (l : F → ℕ) (q : ℕ) (α : F → ℝ) :
    kernel l q α = ∑ t : Draws l q, χ (∑ i, α i * noise t i) := by
  have h : ∀ t : Draws l q, χ (∑ i, α i * noise t i) =
      ∏ a, ∏ i, χ ((t a i).val * α i) := by
    intro t
    simp only [noise, Int.cast_sum, Int.cast_natCast, Finset.mul_sum]
    rw [sum_comm]
    simp only [χ_sum, mul_comm]
  simp_rw [h]
  have hw : (∏ i, wave (l i) (α i)) =
      ∑ t : (∀ i, Fin (l i)), ∏ i, χ ((t i).val * α i) :=
    Fintype.prod_sum (fun i (a : Fin (l i)) => χ (a.val * α i))
  simpa only [kernel, hw, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using (Fintype.prod_sum (fun (_ : Fin q) (t : ∀ i, Fin (l i)) =>
      ∏ i, χ ((t i).val * α i)))

theorem kernel_small (l : F → ℕ) (q : ℕ) (α : F → ℝ)
    (i : F) (hx : |α i| ≤ 1 / 2) (hl : 1 ≤ l i * |α i|) :
    ‖kernel l q α‖ ^ 2 * 2 ^ (2 * q) ≤ ((∏ i, (l i : ℝ)) ^ q) ^ 2 := by
  classical
  have hw : 2 * (∏ j, ‖wave (l j) (α j)‖) ≤ ∏ j, (l j : ℝ) := by
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => (l j : ℝ)) (mem_univ i),
      ← mul_assoc]
    exact mul_le_mul (by linarith [wave_small hx hl])
      (prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => wave_le _ _))
      (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  rw [kernel, norm_pow, norm_prod, mul_comm 2 q, pow_mul, ← mul_pow, mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hw q) 2

/-- Subtracting a second draw multiplies the Fourier factor by its
complex conjugate, giving a nonnegative real weight. -/
theorem pair_sum [DecidableEq F] (l : F → ℕ) (q : ℕ) (α : F → ℝ) (a : ℝ) :
    χ a * (↑(‖kernel l q α‖ ^ 2) : ℂ) =
      ∑ t : Draws l q, ∑ u : Draws l q,
        χ (a + (∑ i, α i * noise t i) - (∑ i, α i * noise u i)) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', kernel_sum, map_sum, ← mul_assoc,
    Finset.mul_sum _ _ (χ a), Finset.sum_mul]
  simp only [Finset.mul_sum, χ_sub, χ_add]

variable {L R : F → U} {p : U → ℕ} {e : U → ℤ}

abbrev Frequencies (p : U → ℕ) := ∀ u, Fin (p u)

def θ (j : Frequencies p) (u : U) : ℝ := (j u).val / (p u : ℝ)

def α (L R : F → U) (j : Frequencies p) (i : F) : ℝ :=
  (θ j (L i) + θ j (R i)) - round (θ j (L i) + θ j (R i))

omit [Fintype F] [Fintype U] in
theorem dual (L R : F → U) (hp : ∀ u, 0 < p u) (j : Frequencies p) :
    GridDual L R p (θ j) (α L R j) := by
  constructor
  · intro u
    refine ⟨(j u).val, ?_⟩
    simp [θ, div_mul_cancel₀ _ (by exact_mod_cast (hp u).ne' : (p u : ℝ) ≠ 0)]
  · intro i
    refine ⟨-round (θ j (L i) + θ j (R i)), ?_⟩
    simp [α]

/-- Collect both endpoints of each edge. -/
theorem collect [DecidableEq U] (L R : F → U) (z : F → ℤ) (t : U → ℝ) :
    ∑ u, t u * (gridIncident L R z u : ℝ) =
      ∑ i, (t (L i) + t (R i)) * z i := by
  simp only [gridIncident, Int.cast_sum, Int.cast_add, Int.cast_ite, Int.cast_zero,
    Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun u i => t u * if R i = u then (z i : ℝ) else 0)]
  simp [mul_ite, add_mul, Finset.sum_add_distrib]

theorem dual_sum [DecidableEq U] (L R : F → U) (j : Frequencies p) (z : F → ℤ) (e : U → ℤ) :
    χ ((∑ i, α L R j i * z i) - ∑ u, θ j u * e u) =
      ∏ u, χ ((j u).val * (((gridIncident L R z u - e u : ℤ) : ℝ) / p u)) := by
  rw [← χ_sum]
  simp_rw [show ∀ u, (j u).val * (((gridIncident L R z u - e u : ℤ) : ℝ) / p u) =
    θ j u * (gridIncident L R z u : ℝ) - θ j u * e u by
      intro u
      rw [Int.cast_sub, θ]
      ring]
  rw [sum_sub_distrib, collect]
  apply χ_congr
  refine ⟨∑ i, -round (θ j (L i) + θ j (R i)) * z i, ?_⟩
  simp only [sub_sub_sub_cancel_right, ← sum_sub_distrib, Int.cast_sum, Int.cast_mul, Int.cast_neg]
  exact sum_congr rfl fun i _ => by unfold α; ring

theorem frequencies_cancel [DecidableEq U] {z : F → ℤ} (hp : ∀ u, 0 < p u)
    (h : ¬ ∀ u, (p u : ℤ) ∣ gridIncident L R z u - e u) :
    (∑ j : Frequencies p, χ ((∑ i, α L R j i * z i) - ∑ u, θ j u * e u)) = 0 := by
  obtain ⟨u, hu⟩ := not_forall.mp h
  simp_rw [dual_sum]
  rw [← Fintype.prod_sum (fun u (a : Fin (p u)) =>
    χ (a.val * (((gridIncident L R z u - e u : ℤ) : ℝ) / p u)))]
  exact prod_eq_zero (mem_univ u) (wave_vanish (hp u) hu)

def term (L R : F → U) (l : F → ℕ) (q : ℕ) (w : F → ℤ) (e : U → ℤ)
    (j : Frequencies p) : ℂ :=
  χ ((∑ i, α L R j i * w i) - ∑ u, θ j u * e u) *
    (↑(‖kernel l q (α L R j)‖ ^ 2) : ℂ)

theorem no_draws [DecidableEq U] [DecidableEq F] (hp : ∀ u, 0 < p u) (w : F → ℤ)
    (hn : ∀ t s : Draws l q,
      ¬ ∀ u, (p u : ℤ) ∣ gridIncident L R (fun i => w i + noise t i - noise s i) u - e u) :
    (∑ j : Frequencies p, term L R l q w e j) = 0 := by
  simp only [term, pair_sum]
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun s _ => ?_
  refine Eq.trans ?_ (frequencies_cancel hp (hn t s))
  apply sum_congr rfl
  intro j _
  simp only [Int.cast_sub, Int.cast_add, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  congr 1
  ring

/-- At the trivial character all the draws contribute one. -/
theorem term_zero (L R : F → U) (l : F → ℕ) (q : ℕ) (w : F → ℤ) (e : U → ℤ)
    (j : Frequencies p) (hj : ∀ u, (j u).val = 0) :
    (term L R l q w e j).re = ((∏ i, (l i : ℝ)) ^ q) ^ 2 := by
  simp only [term, θ, α, hj, Nat.cast_zero, zero_div, zero_add, round_zero, Int.cast_zero,
    sub_zero, zero_mul, sum_const_zero, χ_zero, one_mul, Complex.ofReal_re]
  simp [kernel, α, θ, hj, norm_pow, norm_prod]

variable {κ ω : F → ℝ} {Λ ε : ℝ}

/-- Each short combination of rounding errors is at most one
quarter of a full turn, hence the term has nonnegative real part. -/
theorem term_short (hp : ∀ u, 0 < p u) (hκ : ∀ i, 0 < κ i)
    (hshort : ∀ i, 2 * (Fintype.card F : ℝ) * Λ ≤ κ i)
    (hc : GridCompatible L R p κ Λ ω e)
    (l : F → ℕ) (q : ℕ) (j : Frequencies p) (hs : GridShort κ Λ (α L R j)) :
    0 ≤ (term L R l q (fun i => round (ω i)) e j).re := by
  obtain ⟨m, hm⟩ := hc _ _ (dual L R hp j) hs
  let δ := fun i => α L R j i * ((round (ω i) : ℝ) - ω i)
  have hδ : |∑ i, δ i| ≤ 1 / 4 := by
    apply (abs_sum_le_sum_abs _ _).trans
    rcases isEmpty_or_nonempty F with he | he
    · simp
    have hn : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
    apply (sum_le_card_nsmul _ _ ((1/4 : ℝ) / Fintype.card F) ?_).trans
    · rw [card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
    · intro i _
      have ha : 2 * (Fintype.card F : ℝ) * |α L R j i| ≤ 1 := by
        apply le_of_mul_le_mul_left _ (hκ i)
        rw [mul_one, mul_comm (κ i), mul_assoc, mul_comm |α L R j i|]
        exact (mul_le_mul_of_nonneg_left (hs i) (by positivity)).trans (hshort i)
      unfold δ
      rw [abs_mul, abs_sub_comm]
      apply (mul_le_mul_of_nonneg_left (abs_sub_round _) (abs_nonneg _)).trans
      rw [le_div_iff₀ hn]
      linarith
  have hχ : χ ((∑ i, α L R j i * (round (ω i) : ℝ)) - ∑ u, θ j u * e u) = χ (∑ i, δ i) := by
    apply χ_congr
    refine ⟨m, ?_⟩
    simp only [δ, mul_sub, sum_sub_distrib]
    linarith
  unfold term
  rw [hχ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (χ_re_nonneg hδ) (sq_nonneg _)

/-- One edge suffices to suppress a long combination. -/
theorem term_long (hε : 0 < ε) (hq : 0 < q) (hwide : 4 * (q : ℝ) ≤ ε * Λ)
    (hl : ∀ i, ε * κ i ≤ 4 * (q : ℝ) * l i)
    (w : F → ℤ) (e : U → ℤ) (j : Frequencies p) (hs : ¬ GridShort κ Λ (α L R j)) :
    - (((∏ i, (l i : ℝ)) ^ q) ^ 2 / 2 ^ (2*q)) ≤ (term L R l q w e j).re := by
  obtain ⟨i, hi⟩ := not_forall.mp hs
  have ha : 1 ≤ l i * |α L R j i| := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4 * (q : ℝ))
    rw [mul_one, ← mul_assoc]
    exact (hwide.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hi) hε.le)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hl i) (abs_nonneg _))
  have hk := kernel_small l q (α L R j) i (abs_sub_round _) ha
  have hab := (abs_le.mp (Complex.abs_re_le_norm (term L R l q w e j))).1
  apply le_trans _ hab
  rw [neg_le_neg_iff, term, norm_mul, norm_χ, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), le_div_iff₀ (by positivity)]
  exact hk

/-- The positive zero frequency dominates the total possible negative
contribution from all long combinations. -/
theorem positive_sum [DecidableEq U] (hp : ∀ u, 0 < p u) (hκ : ∀ i, 0 < κ i)
    (hε : 0 < ε) (hq : 0 < q) (hwide : 4 * (q : ℝ) ≤ ε * Λ)
    (hl : ∀ i, ε * κ i ≤ 4 * (q : ℝ) * l i)
    (hshort : ∀ i, 2 * (Fintype.card F : ℝ) * Λ ≤ κ i)
    (hpcount : (∏ u, p u) < 2 ^ (2*q)) (hc : GridCompatible L R p κ Λ ω e) :
    0 < (∑ j : Frequencies p, term L R l q (fun i => round (ω i)) e j).re := by
  classical
  let A : Frequencies p → ℝ := fun j => (term L R l q (fun i => round (ω i)) e j).re
  let B := ((∏ i, (l i : ℝ)) ^ q) ^ 2
  have hB : 0 < B := by
    have h : 0 < ∏ i, (l i : ℝ) := by
      refine prod_pos fun i _ =>
        pos_of_mul_pos_right ((mul_pos hε (hκ i)).trans_le (hl i)) (by positivity)
    exact pow_pos (pow_pos h q) 2
  let j₀ : Frequencies p := fun u => ⟨0, hp u⟩
  have hz : A j₀ = B := term_zero _ _ _ _ _ _ _ (fun _ => rfl)
  have hj (j : Frequencies p) : -(B / 2 ^ (2*q)) ≤ A j := by
    by_cases h : GridShort κ Λ (α L R j)
    · exact le_trans (by exact neg_nonpos.mpr (by positivity)) (term_short hp hκ hshort hc l q j h)
    · exact term_long hε hq hwide hl _ _ j h
  have hs : B ≤ ∑ j, (A j + B / 2 ^ (2*q)) := by
    apply le_trans _ (single_le_sum (f := fun j => A j + B / 2 ^ (2*q))
      (fun j _ => neg_le_iff_add_nonneg.mp (hj j)) (mem_univ j₀))
    rw [hz]
    exact le_add_of_nonneg_right (by positivity)
  have hm : (Fintype.card (Frequencies p) : ℝ) < 2 ^ (2*q) := by
    simp only [Frequencies, Fintype.card_pi, Fintype.card_fin]
    exact_mod_cast hpcount
  have hlt : (Fintype.card (Frequencies p) : ℝ) * (B / 2 ^ (2*q)) < B := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm B]
    exact mul_lt_mul_of_pos_right hm hB
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hs
  rw [Complex.re_sum]
  change 0 < ∑ j, A j
  linarith

omit [Fintype F] in
/-- Choose the length of each uniform draw by rounding down. -/
theorem lengths (hq : 0 < q) (hsmall : ∀ i, 4 * (q : ℝ) ≤ ε * κ i) :
    ∃ l : F → ℕ, (∀ i, ε * κ i ≤ 4 * (q : ℝ) * l i) ∧
      ∀ i, 1/2 + (q : ℝ) * l i ≤ ε * κ i := by
  refine ⟨fun i => ⌊ε * κ i / (2*q)⌋₊, ?_, ?_⟩
  · intro i
    have h := (div_lt_iff₀ (by positivity : (0:ℝ) < 2*q)).mp
      (Nat.lt_floor_add_one (ε * κ i / (2*q)))
    linarith [hsmall i]
  · intro i
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2*q)).mp
      (Nat.floor_le (by exact div_nonneg (le_trans (by positivity) (hsmall i)) (by positivity)))
    linarith [hsmall i]

omit [Fintype F] in
theorem box (hl : ∀ i, 1/2 + (q : ℝ) * l i ≤ ε * κ i)
    (t s : Draws l q) (ω : F → ℝ) (i : F) :
    |((round (ω i) + noise t i - noise s i : ℤ) : ℝ) - ω i| ≤ ε * κ i := by
  obtain ⟨ht,ht'⟩ := noise_bound t i
  obtain ⟨hs,hs'⟩ := noise_bound s i
  obtain ⟨ha,hb⟩ := abs_le.mp (abs_sub_round (ω i))
  rw [Int.cast_sub, Int.cast_add, abs_le]
  constructor <;> linarith [hl i, Int.cast_nonneg (R := ℝ) ht, Int.cast_nonneg (R := ℝ) hs]

end
end Rounding

open Rounding

/-- Finite rounding criterion. The short congruences are tested on
all real representatives. Each outcome lies in the required box, and
the Fourier estimate guarantees an outcome satisfying all congruences. -/
theorem grid_rounding {U F : Type*} [Fintype U] [Fintype F] [DecidableEq U]
    {L R : F → U} {p : U → ℕ} {κ ω : F → ℝ} {e : U → ℤ} {Λ ε : ℝ}
    (q : ℕ) (hq : 0 < q) (hp : ∀ u, 0 < p u) (hκ : ∀ i, 0 < κ i)
    (hε : 0 < ε) (hsmall : ∀ i, 4 * (q : ℝ) ≤ ε * κ i)
    (hwide : 4 * (q : ℝ) ≤ ε * Λ)
    (hshort : ∀ i, 2 * (Fintype.card F : ℝ) * Λ ≤ κ i)
    (hpcount : (∏ u, p u) < 2 ^ (2*q)) (hc : GridCompatible L R p κ Λ ω e) :
    ∃ z : F → ℤ, (∀ u, (p u : ℤ) ∣ gridIncident L R z u - e u) ∧
      ∀ i, |(z i : ℝ) - ω i| ≤ ε * κ i := by
  classical
  obtain ⟨l, hl, hb⟩ := lengths hq hsmall
  have h := positive_sum hp hκ hε hq hwide hl hshort hpcount hc
  by_contra hn
  have hzero := no_draws (L := L) (R := R) (e := e) (l := l) (q := q) hp
    (fun i => round (ω i)) (fun t s hs => hn ⟨_, hs, box hb t s ω⟩)
  rw [hzero, Complex.zero_re] at h
  exact lt_irrefl _ h


/-- Both tolerance and norm pairs used in the tree argument follow
from one bound on the product of the gains and one lower bound on
capacities. B is the numerical parameter R of the appendix, and A
denotes the minimum gain P or Q. -/
theorem grid_rounding_scales {U F : Type*} [Fintype U] [Fintype F] [DecidableEq U]
    {L R : F → U} {p : U → ℕ} {κ ω : F → ℝ} {e : U → ℤ} {Λ ε B A : ℝ}
    (hb : 64 ≤ B) (ha : B^100 ≤ A) (hp : ∀ u, 0 < p u)
    (hcap : ∀ i, A^2 ≤ B * κ i) (hf : (Fintype.card F : ℝ) ≤ B)
    (hu : Fintype.card U ≤ Fintype.card F + 1)
    (hmax : ∀ u, p u ≤ 2 ^ ⌈B⌉₊)
    (choice : (ε = 1/32 ∧ Λ = B^6) ∨ (ε = B^28/A ∧ Λ = A/B^22))
    (hc : GridCompatible L R p κ Λ ω e) :
    ∃ z : F → ℤ, (∀ u, (p u : ℤ) ∣ gridIncident L R z u - e u) ∧
      ∀ i, |(z i : ℝ) - ω i| ≤ ε * κ i := by
  have h1 : (1:ℝ) ≤ B := by linarith
  have hb' : 0 < B := by linarith
  have ha' : 0 < A := lt_of_lt_of_le (by positivity) ha
  let q := ⌈B^3⌉₊
  have hq : 0 < q := Nat.ceil_pos.mpr (by positivity)
  have hsize : (∏ u, p u) < 2 ^ (2*q) := by
    apply lt_of_le_of_lt (prod_le_prod (fun _ _ => Nat.zero_le _) (fun u _ => hmax u))
    rw [prod_const, card_univ, ← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    have hu' : (Fintype.card U : ℝ) ≤ (Fintype.card F : ℝ) + 1 := by exact_mod_cast hu
    have hprod := mul_le_mul (show (⌈B⌉₊ : ℝ) ≤ 2 * B by linarith [Nat.ceil_lt_add_one hb'.le])
      (show (Fintype.card U : ℝ) ≤ 2 * B by linarith) (by positivity) (by positivity)
    have hlt : (⌈B⌉₊ : ℝ) * (Fintype.card U : ℝ) < 2 * (q : ℝ) := by
      have hbig : 2*B < B^2 := by nlinarith
      have hq' : B^3 ≤ (q : ℝ) := Nat.le_ceil _
      nlinarith [mul_lt_mul_of_pos_right hbig hb']
    exact_mod_cast hlt
  have hwt : 4 * (q : ℝ) ≤ B^6 / 32 := by
    have h3 : (256 : ℝ) ≤ B^3 := by
      have h : (64:ℝ)^3 ≤ B^3 := pow_le_pow_left₀ (by norm_num) hb 3
      linarith
    have hq' : (q : ℝ) < B^3 + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ B^3 by positivity)]
  have hchoice : 0 < ε ∧ Λ ≤ A ∧ B^6 / 32 ≤ ε * Λ := by
    rcases choice with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨by norm_num, (pow_le_pow_right₀ h1 (by decide : 6 ≤ 100)).trans ha, by linarith⟩
    · refine ⟨by positivity, div_le_self ha'.le (one_le_pow₀ h1), ?_⟩
      rw [show B^28 / A * (A / B^22) = B^6 by field_simp]
      linarith [show 0 ≤ B^6 by positivity]
  obtain ⟨he, hΛ, heΛ⟩ := hchoice
  have hκ (i : F) : 2 * B * A ≤ κ i := by
    have he' : 2 * B^2 ≤ A := by
      apply le_trans _ ((pow_le_pow_right₀ h1 (by decide : 3 ≤ 100)).trans ha)
      nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ B^2 by positivity)]
    apply le_of_mul_le_mul_left _ hb'
    apply le_trans _ (hcap i)
    nlinarith [mul_le_mul_of_nonneg_right he' ha'.le]
  refine grid_rounding q hq hp (fun i => lt_of_lt_of_le (by positivity) (hκ i)) he ?_
    (hwt.trans heΛ) ?_ hsize hc
  · intro i
    have hi : A ≤ 2 * B * A := by nlinarith
    exact (hwt.trans heΛ).trans (mul_le_mul_of_nonneg_left (hΛ.trans (hi.trans (hκ i))) he.le)
  · intro i
    exact (mul_le_mul_of_nonneg_left hΛ (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) ha'.le).trans (hκ i))

end BDR.Sharp
