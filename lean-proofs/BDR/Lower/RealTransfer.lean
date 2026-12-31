import BDR.Lower.RealRates
import BDR.Lower.Reduction

/-!
# The statement with real constants

Rounding the final time down just expresses that the number of
steps is an integer. The clause exponent and the two exponential
rates are real.
-/
namespace BDR.Lower

def realSAT (c ρ : ℝ) : Prop :=
  ∃ (M : Decider) (A : ℝ), finiteWork M ∧ 0 < A ∧
    ∀ (v : ℕ) (F : Formula v),
      (2 ≤ v ∧ (F.clauses.size : ℝ) ≤ (v : ℝ)^c ∧ ∀ C ∈ F.clauses.toList, C.Nodup) →
      ∃ b : Bool, (b = true ↔ satisfiable F) ∧
        run M (cnfInput F) [b] ⌊A * (2 : ℝ) ^ (ρ * (v : ℝ))⌋₊

def realBDR (δ : ℝ) : Prop :=
  ∃ (M : Decider) (A : ℝ), finiteWork M ∧ 0 < A ∧
    ∀ (n : ℕ) (d : Fin n → ℕ), valid d →
      ∃ b : Bool, (b = true ↔ bipartite d) ∧
        run M (degreeInput d) [b] ⌊A * doubleExp δ n⌋₊

theorem rates_sat {c ρ : ℝ} (hr : 0 < ρ)
    (h : fastSAT ⌈c⌉₊ ⌈1 / ρ⌉₊) : realSAT c ρ := by
  obtain ⟨M, A, u, v, dec⟩ := h
  refine ⟨M, A, u, by exact_mod_cast v, ?_⟩
  intro n F f
  obtain ⟨b, k, ⟨r⟩⟩ := dec n F ⟨f.1, rounded_clauses f.1 f.2.1, f.2.2⟩
  exact ⟨b, k, ⟨⟨r.toEvalsTo, r.steps_le_m.trans (rounded_sat hr n A)⟩⟩⟩

theorem rates_bdr {K : ℕ} (hk : 0 < K)
    (h : realBDR (1 / (2 * (K : ℝ)))) : fastBDR K := by
  obtain ⟨M, A, u, v, dec⟩ := h
  refine ⟨M, 2 * ⌈A⌉₊, u, Nat.mul_pos (by decide) (Nat.ceil_pos.mpr v), ?_⟩
  intro n d f
  obtain ⟨b, k, ⟨r⟩⟩ := dec n d f
  exact ⟨b, k, ⟨⟨r.toEvalsTo, r.steps_le_m.trans (rounded_budget f.1 hk v)⟩⟩⟩

theorem rates_sat_back {c k : ℕ} (hk : 0 < k)
    (h : realSAT c (1 / (k : ℝ))) : fastSAT c k := by
  obtain ⟨M, A, fin, pos, dec⟩ := h
  refine ⟨M, 2 * ⌈A⌉₊, fin, Nat.mul_pos (by decide) (Nat.ceil_pos.mpr pos), ?_⟩
  intro v F f
  have hc : (F.clauses.size : ℝ) ≤ (v : ℝ) ^ (c : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast f.2.1
  obtain ⟨b, eq, ⟨r⟩⟩ := dec v F ⟨f.1, hc, f.2.2⟩
  exact ⟨b, eq, ⟨⟨r.toEvalsTo, r.steps_le_m.trans (sat_budget hk pos v)⟩⟩⟩

/-- Integer clause exponents and reciprocal integer rates give the
same hypothesis as positive real clause exponents and rates. -/
theorem cnfETH_iff :
    polynomialSizeCNFETH ↔ ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ¬ realSAT c ρ := by
  constructor
  · rintro ⟨c, k, hc, hk, h⟩
    exact ⟨c, 1 / (k : ℝ), by positivity, by positivity,
      fun e => h (rates_sat_back hk e)⟩
  · rintro ⟨c, ρ, hc, hr, h⟩
    exact ⟨⌈c⌉₊, ⌈1 / ρ⌉₊, Nat.ceil_pos.mpr hc, Nat.ceil_pos.mpr (by positivity),
      fun e => h (rates_sat hr e)⟩

theorem lower_real (h : ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ¬ realSAT c ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ¬ realBDR δ := by
  obtain ⟨K, hk, t⟩ := lower_bound (cnfETH_iff.mpr h)
  exact ⟨1 / (2 * (K : ℝ)), by positivity, fun e => t (rates_bdr hk e)⟩

end BDR.Lower
