import BDR.GridSingle

/-!
# From the three tests on representatives to a balanced exchange

There is one sample per superblock. First discard those that fail the
single-edge test. Among the survivors discard those that fail a test
on two trajectories. The remaining samples pass all the tests needed
for the common-row argument. Each of these three disjoint sets is
too small for their union to cover the superblocks.
-/

namespace BDR.Sharp
open Finset

/-- Bound for samples failing one of the two high-path tests. -/
def ConfigBound (T₀ : ℕ) : Prop :=
  ∀ {n H q T : ℕ} {G : MarkedGrid n H q}, T₀ ≤ T → 2^(3000*T) ≤ q →
    ¬G.HasExchange → ∀ (S : Finset ℕ) (F : ∀ a ∈ S, Sample G T a),
      (∀ a (ha : a ∈ S), ¬(F a ha).Config) → S.card ≤ 2^(9*T)

/-- Bound for samples on which the common-row argument applies. -/
def GrowthBound (T₀ : ℕ) : Prop :=
  ∀ {n H q T : ℕ} {G : MarkedGrid n H q}, T₀ ≤ T → 2^(3000*T) ≤ q →
    ¬G.HasExchange → GridCommon.commonConstant * gridDepth T n < T^2 →
    ∀ (S : Finset ℕ) (F : ∀ a ∈ S, Sample G T a),
      (∀ a (ha : a ∈ S), GridCommon.Tests T (gridDepth T n) (T^5) (F a ha).A.u) →
      S.card ≤ 2^(9*T)

theorem exchange_of_bounds {T₀ n H q T : ℕ} {G : MarkedGrid n H q}
    (config_bound : ConfigBound T₀) (growth_bound : GrowthBound T₀)
    (ht : 4096 ≤ T) (ht₀ : T₀ ≤ T) (hn : Nat.log 2 n + 1 ≤ T^3)
    (hh : T^5+2 ≤ H) (hq : 2^(3000*T) ≤ q)
    (small : GridCommon.commonConstant * gridDepth T n < T^2) : G.HasExchange := by
  classical
  by_contra no
  let all := range (2^(10*T))
  let F (a) (ha : a ∈ all) : Sample G T a :=
    Classical.choice (sample_exists ht hn hh hq no (mem_range.mp ha))
  let single (a) := ∀ ha : a ∈ all, (F a ha).Single
  let config (a) := ∀ ha : a ∈ all, (F a ha).Config
  let keep := all.filter single
  have sub (a) (ha : a ∈ keep) : a ∈ all := (mem_filter.mp ha).1
  have first : (all.filter fun a => ¬ single a).card ≤ 2^(9*T) := by
    apply single_bound ht hq no _ (fun a ha => F a (mem_filter.mp ha).1)
    intro a ha good
    exact (mem_filter.mp ha).2 (fun _ => good)
  have second : (keep.filter fun a => ¬ config a).card ≤ 2^(9*T) := by
    apply config_bound ht₀ hq no _ (fun a ha => F a (sub a (mem_filter.mp ha).1))
    intro a ha good
    exact (mem_filter.mp ha).2 (fun _ => good)
  have third : (keep.filter config).card ≤ 2^(9*T) := by
    apply growth_bound ht₀ hq no small _ (fun a ha => F a (sub a (mem_filter.mp ha).1))
    intro a ha
    obtain ⟨ha',good⟩ := mem_filter.mp ha
    exact ⟨(mem_filter.mp ha').2 (sub a ha'), good (sub a ha')⟩
  have left := card_filter_add_card_filter_not (s := all) single
  have right := card_filter_add_card_filter_not (s := keep) config
  have count : all.card = 2^(10*T) := card_range _
  have many : 4 * 2^(9*T) ≤ 2^(10*T) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2+9*T ≤ 10*T by omega)
    rwa [Nat.pow_add] at h
  have pos : 0 < 2^(9*T) := Nat.pow_pos (by decide)
  change keep.card + _ = _ at left
  omega

/-- Choose one index large enough for the common-row bound and both
size thresholds. The depth is at least one, even for the empty input. -/
theorem noLargeObstructions_of_bounds {T₀ : ℕ}
    (config_bound : ConfigBound T₀) (growth_bound : GrowthBound T₀) :
    NoLargeObstructions := by
  rintro ⟨f, hf⟩
  let L := max 4096 T₀
  let k := GridCommon.commonConstant + L^2
  let X := f k
  obtain ⟨_, _, hn, bound⟩ := hf k
  have depth : 1 ≤ gridDepth X.T X.n := Nat.le_add_right _ _
  have lt : k+1 < X.T^2 := (Nat.le_mul_of_pos_right (k+1) depth).trans_lt bound
  have large : L ≤ X.T := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le 2
    unfold k at lt
    omega
  have small : GridCommon.commonConstant * gridDepth X.T X.n < X.T^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show GridCommon.commonConstant ≤ k+1 by
      unfold k; omega)) bound
  exact X.noExchange (exchange_of_bounds config_bound growth_bound
    ((le_max_left _ _).trans large) ((le_max_right _ _).trans large) hn le_rfl le_rfl small)

theorem balancedGrid_of_bounds {T₀ : ℕ}
    (config_bound : ConfigBound T₀) (growth_bound : GrowthBound T₀) : BalancedGridLemma :=
  balancedGrid_of_noLargeObstructions (noLargeObstructions_of_bounds config_bound growth_bound)

end BDR.Sharp
