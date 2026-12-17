import BDR.Pathwidth
import Mathlib.Data.Fintype.Prod

namespace BDR.Layout
variable {E : Type}

def xr (r : E → ℕ) (e : E) := if r e % 2 = 0 then r e else r e + 1
def yr (r : E → ℕ) (e : E) := if r e % 2 = 0 then r e + 1 else r e

structure Ordered (x y : E → ℕ) (tag : E → Bool) : Prop where
  injX : Function.Injective x
  injY : Function.Injective y
  mono : ∀ a b, tag a = tag b → x a < x b → y a < y b

structure Rows (x y : E → ℕ) (tag : E → Bool) (r : E → ℕ) : Prop where
  monoX : ∀ a b, x a < x b → xr r a ≤ xr r b
  monoY : ∀ a b, y a < y b → yr r a ≤ yr r b
  same : ∀ a b, r a = r b → tag a = tag b
  alt : ∀ a b, r a + 1 = r b → tag a ≠ tag b

structure Times (x y r time : E → ℕ) : Prop where
  inj : Function.Injective time
  monoX : ∀ a b, xr r a = xr r b → x a < x b → time a < time b
  monoY : ∀ a b, yr r a = yr r b → y a < y b → time a < time b

def row (r : E → ℕ) (v : E × Bool) := if v.2 then r v.1 + 1 else r v.1

end BDR.Layout
