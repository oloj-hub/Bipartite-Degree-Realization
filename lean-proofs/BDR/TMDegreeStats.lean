import BDR.TMTable
import BDR.Necessity

/-! # Sums and excesses shared by the grade and block tests -/

namespace BDR.Machine

variable {E : Env} {n : E → ℕ} {d : ∀ i, Fin (n i) → ℕ}

theorem Degrees.sum (h : Degrees E d) : Val E (fun i => ∑ v, d i v) :=
  h.count.sumFin d (fun r _ hv => (h.pull r).atIndex hv)

theorem Degrees.excess (h : Degrees E d) {s : ∀ i, Finset (Fin (n i))}
    (u : Mask E s) {t : E → ℕ} (v : Val E t) :
    Val E (fun i => BDR.excess (d i) (s i) (t i)) :=
  u.sum h.count (fun i j => d i j - t i)
    (fun r _ hj => ((h.pull r).atIndex hj).sub (v.pull r))

theorem Val.finEq {x y : ∀ z, Fin (n z)}
    (a : Val E (fun z => (x z).val)) (b : Val E (fun z => (y z).val)) :
    Check E (fun z => x z = y z) :=
  (a.eq b).iff (fun _ => Fin.ext_iff.symm)

end BDR.Machine
