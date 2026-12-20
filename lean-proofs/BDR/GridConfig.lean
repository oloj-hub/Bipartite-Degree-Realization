import BDR.GridExtract
import BDR.GridHighOrder

/-! # The two high-path tests across all representatives -/

namespace BDR.Sharp

/-- For each failing sample, encode its two trajectories and the
distinguished visits. Too many failures would give the same tests
in separate superblocks and hence a balanced exchange. -/
theorem config_bound {n H q T : ℕ} {G : MarkedGrid n H q}
    (ht : 4096 ≤ T) (hq : 2^(3000*T) ≤ q) (no : ¬G.HasExchange)
    (S : Finset ℕ) (F : ∀ a ∈ S, Sample G T a)
    (bad : ∀ a (ha : a ∈ S), ¬(F a ha).Config) :
    S.card ≤ 2^(9*T) :=
  Trajectory.HighConfig.labels_bound ht hq no F
    (fun a ha => (F a ha).config_labels ht hq (bad a ha))

end BDR.Sharp
