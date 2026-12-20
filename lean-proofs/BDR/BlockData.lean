import BDR.PacketList
import BDR.BlockProfile

namespace BDR.Sharp

/-- A label records the block interval, its selected occurrences, the
profile above it, the first and last requested cutoff blocks, and
the outer grade bounds of that range. -/
structure Data (n m : ℕ) where
  lo : Grade n
  hi : Grade n
  R : Finset (Fin n)
  a : Grade n
  e : Fin (n ^ 2 + 1)
  p : Grade m
  q : Grade m
  L : Grade n
  U : Grade n
  deriving DecidableEq

/-- Only allocations from the list excluding small packets are available as labels. -/
abbrev BLabel {n : ℕ} (d : Fin n → ℕ) (m : ℕ) :=
  {a : Data n m // Listed d (vertices d a.lo a.hi) a.R}

end BDR.Sharp
