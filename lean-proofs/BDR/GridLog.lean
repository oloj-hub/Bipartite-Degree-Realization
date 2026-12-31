import BDR.GridBalanced
import BDR.GridInterpolation
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Lemma A.3, balanced exchanges on a marked grid -/

namespace BDR.Sharp

/-- Taking c = 1/(2a) leaves room for the extra unit in the integer
logarithm. The bound here uses the real binary logarithm. -/
theorem balanced_grid_log :
    ∃ (c : ℝ) (T₀ : ℕ), 0 < c ∧
      ∀ T n H q : ℕ, T₀ ≤ T → T^5 + 2 ≤ H → 2^(3000*T) ≤ q →
        Real.logb 2 n ≤ c * (T : ℝ)^3 → ∀ G : MarkedGrid n H q, G.HasExchange := by
  obtain ⟨T₀,a,ha,grid⟩ := balanced_grid
  refine ⟨1/(2*a),max T₀ (2*a),by positivity,?_⟩
  intro T n H q ht hh hq bound G
  refine grid T n H q ((le_max_left _ _).trans ht) hh hq ?_ G
  have floor : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    simpa using Real.natLog_le_logb n 2
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at bound
  have low : Nat.log 2 n * (2*a) ≤ T^3 := by
    exact_mod_cast (mul_le_mul_of_nonneg_right floor (by positivity : 0 ≤ 2*(a:ℝ))).trans bound
  have high : 2*a ≤ T^3 := ((le_max_right _ _).trans ht).trans (Nat.le_self_pow (by decide) _)
  rw [Nat.mul_add,Nat.mul_one]
  rw [← Nat.mul_assoc, Nat.mul_comm (Nat.log 2 n) 2, Nat.mul_assoc, Nat.mul_comm (Nat.log 2 n) a] at low
  omega

/-- Balanced exchange with the real profile bound at every position.
The edge multiplicities z specify the matching of units. -/
theorem balanced_exchange :
    ∃ (c : ℝ) (T₀ : ℕ), 0 < c ∧
      ∀ T n H q : ℕ, T₀ ≤ T → T^5 + 2 ≤ H → 2^(3000*T) ≤ q →
        Real.logb 2 n ≤ c * (T : ℝ)^3 → ∀ G : MarkedGrid n H q,
        ∃ (V : Finset GridVisit) (z : GridVisit → GridVisit → ℕ), V.Nonempty ∧
          (∀ w ∈ V, w.Interior H q) ∧
          (∀ w ∈ V, ∀ v ∈ V, w ≠ v → w.Separated v) ∧
          (∀ w ∈ V, ∀ v ∈ V, 0 < z w v → w.Edge v) ∧
          ∀ w ∈ V, let g := MarkedGrid.incident V z w
                   0 < g ∧ ∃ p : GridSelection,
                     p.Inside (G.pos w.row) (G.up w.row) (G.down w.row)
                       (G.mark w.row w.left) (G.mark w.row w.right) ∧
                     p.gain (G.pos w.row) = g ∧
                     ∀ s : ℝ, 0 ≤ s → s ≤ n →
                       0 ≤ p.realProfile (G.pos w.row) s ∧
                       p.realProfile (G.pos w.row) s ≤ g := by
  obtain ⟨c,T₀,hc,h⟩ := balanced_grid_log
  refine ⟨c,T₀,hc,?_⟩
  intro T n H q ht hh hq hn G
  obtain ⟨V,z,ne,inside,sep,edges,good⟩ := h T n H q ht hh hq hn G
  refine ⟨V,z,ne,inside,sep,edges,?_⟩
  intro w hw
  obtain ⟨pos,p,realizes⟩ := good w hw
  exact ⟨pos,p,realizes.1,realizes.2.1,fun _ hs hs' => realizes.profile_real hs hs'⟩

end BDR.Sharp

namespace BDR

alias lemma_A_3 := Sharp.balanced_exchange

end BDR
