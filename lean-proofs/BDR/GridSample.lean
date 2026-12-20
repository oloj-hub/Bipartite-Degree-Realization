import BDR.GridChosen
import BDR.GridData
import BDR.GridTwoRows

/-! # Samples from a putative obstruction -/

namespace BDR.Sharp
open GridCommon

variable {n H q a T : ℕ} {G : MarkedGrid n H q}

/-- One common set of choices per superblock, made before selecting any test. -/
structure Sample (G : MarkedGrid n H q) (T a : ℕ) where
  R : Representative G T a
  A : HeightArray G T
  root : A.I (12*T) = R.panelInterval R.b
  reg : Regular T (gridDepth T n) (T^5) A.u
  B : HeightArray.Chosen A

theorem sample_exists (ht : 4096 ≤ T) (hn : Nat.log 2 n + 1 ≤ T^3)
    (hh : T^5+2 ≤ H) (hq : 2^(3000*T) ≤ q) (no : ¬G.HasExchange)
    (ha : a < 2^(10*T)) : Nonempty (Sample G T a) := by
  obtain ⟨R⟩ := representative G (by omega : 64 ≤ T) ha
  obtain ⟨A,root,reg⟩ := R.regular_array (by omega) hn hh hq no
  obtain ⟨B⟩ := A.exists_chosen R hq root no
  exact ⟨R,A,root,reg,B⟩

open Trajectory

def Sample.Config (W : Sample G T a) : Prop :=
  ∀ (P : Path T (T^5) W.A.u (2*T)) (Q : Path T (T^5) W.A.u (8*T)) (M : ℕ), Gap P Q M →
    Exclusions (P.floorHeight (gridDepth T n)) P.lowRow (Q.floorHeight (gridDepth T n))
      Q.pair (overlap P Q) (high T)

end BDR.Sharp
