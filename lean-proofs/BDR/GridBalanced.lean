import BDR.GridConfig
import BDR.GridGrowthBound
import BDR.GridMixedEnd

/-! # Balanced exchanges in marked grids

In an exchange-free grid the three classes of superblocks in
`exchange_of_bounds` are all small. The last class would yield an
ordered three-arm tree whose terminal data contradict one of the
three determinant tests.
-/

namespace BDR.Sharp

theorem growth_bound : GrowthBound 4096 := by
  intro n H q T G ht hq no small S F tests
  by_contra! many
  obtain ⟨R,P,X,Y,s,M,wide,margin,hx,hy,lx,ly,signs,cases⟩ :=
    GridBranches.mixed_obstruction ht hq small S F tests many
  exact M.contradiction ht wide margin hq no hx hy lx ly signs cases

/-- Integer form of the balanced exchange lemma (Lemma A.3). -/
theorem balanced_grid : BalancedGridLemma :=
  balancedGrid_of_bounds (T₀ := 4096) (@config_bound) growth_bound

end BDR.Sharp
