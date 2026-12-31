import BDR.Lower.GuardTests

/-! # Uniform generation of the endpoint strips -/
namespace BDR.Lower
open BDR.Machine

def GenStrip (E : Env) (s : E → Strip) := ZVal E (fun x => (s x).U)

namespace GenStrip
variable {E : Env} {s : E → Strip} (v : GenStrip E s)
include v

theorem half : ZVal E (fun x => (s x).half) :=
  (ZVal.const _ 1000).mul (ZVal.pow v 4)
theorem q : ZVal E (fun x => (s x).q) :=
  (ZVal.const _ 2).mul v.half
theorem S : ZVal E (fun x => (s x).S) := v.q.pow 2
theorem width : ZVal E (fun x => (s x).width) := ((ZVal.const _ 8).mul v.q).mul v.S
theorem row : GenStock E (fun x => (s x).row) :=
  (GenStock.fixed ((((ZVal.const _ 5).mul v.q).sub (ZVal.const _ 1)).mul v.S)).add
    (GenStock.loose (v.q.sub (ZVal.const _ 1))
      ((((ZVal.const _ 4).mul v.q).sub (ZVal.const _ 1)).mul v.S))
theorem col : GenStock E (fun x => (s x).col) := GenStock.loose v.width v.half

end GenStrip

structure GenGuard (E : Env) (G : E → Guard) : Prop where
  length : ZVal E (fun x => (G x).L)
  low : GenStrip E (fun x => (G x).low)

namespace GenGuard
variable {E : Env} {G : E → Guard} (v : GenGuard E G)
include v

theorem high : GenStrip E (fun x => (G x).high) := ZVal.add v.low v.low.width
theorem w : ZVal E (fun x => (G x).w) := v.low.width.add v.length
theorem h : ZVal E (fun x => (G x).h) := v.low.q.add v.length
theorem W : ZVal E (fun x => (G x).W) := v.w.add v.high.width
theorem H : ZVal E (fun x => (G x).H) := v.h.add v.high.q
theorem U : ZVal E (fun x => (G x).U) := ZVal.add v.high v.high.width

theorem stockX {p : E → Stock} {n m : E → ℤ} (a : ZVal E n) (b : ZVal E m)
    (j : GenStock E p) : GenStock E (fun x => (G x).stockX (n x) (m x) (p x)) :=
  (((GenStock.loose a (ZVal.const _ 0)).add ((v.low.row.reflect v.low.width).add
    (j.shift v.low.width))).add (v.high.row.shift v.w)).add (GenStock.loose b v.W)

theorem stockY {p : E → Stock} (j : GenStock E p) :
    GenStock E (fun x => (G x).stockY (p x)) :=
  ((v.low.col.reflect v.low.q).add (j.shift v.low.q)).add (v.high.col.shift v.h)

end GenGuard
end BDR.Lower
