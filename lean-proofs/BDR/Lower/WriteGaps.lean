import BDR.Lower.Coordinates

/-! # Computing all gap lengths and positions -/
namespace BDR.Lower
open BDR.Machine

theorem GenPlan.rankVal {E : Env} {T : E → Plan} {j : E → ℕ}
    (v : GenPlan E T) (a : Val E j) : Val E (fun x => rank (T x).d (j x)) := by
  apply Val.cutoff v.d (fun _ => rank_le _ _)
  intro D r t w e
  have h := (Val.const D 2).powVar w (fun _ => by decide)
    ((r.small v.two).mono (fun x => Nat.pow_le_pow_right (by decide)
      ((e x).trans (rank_le _ _))))
  have k := h.mul (Val.const _ 2)
  have c := ((a.pull r).rem k (fun x => by positivity)).zero
  refine (((w.lt (v.d.pull r)).and c).iff ?_)
  intro x
  rw [← Nat.dvd_iff_mod_eq_zero,← pow_succ]
  exact rank_iff.symm

theorem GenPlan.endRankVal {E : Env} {T : E → Plan} {j : E → ℕ}
    (v : GenPlan E T) (a : Val E j) : Val E (fun x => endRank (T x).d (j x)) := by
  have l := v.rankVal a
  have h := v.rankVal a.succ
  exact (val_if (l.le h) h l).congr (fun _ => (max_def _ _).symm)

namespace GenPlan
variable {E : Env} {p : E → Plan} {i : E → ℕ} (v : GenPlan E p)
include v

theorem power (a : Val E i) (b : ∀ x, i x ≤ (p x).d) :
    ZVal E (fun x => (p x).Z ^ i x) :=
  v.Z.powVar a (fun _ => Plan.zp _) (v.size.mono (fun x =>
    Int.toNat_le_toNat (pow_le_pow_right₀ (p x).Zone (b x))))

theorem C : ZVal E (fun x => (p x).C) := v.power v.d (fun _ => le_rfl)
theorem baseM : ZVal E (fun x => (p x).baseM) :=
  (ZVal.const _ 100000000).mul ((v.C.mul v.W).pow 3)

theorem V (a : Val E i) : ZVal E (fun x => (p x).V (i x)) :=
  ZVal.ite (a.zero.or (v.f.le a)) (ZVal.const _ 0)
    (v.baseM.mul (v.power (v.rankVal a) (fun _ => rank_le _ _)))

theorem R : ZVal E (fun x => (p x).R) :=
  ((ZVal.const _ 1000000).mul v.F).mul ((v.baseM.mul v.C).add v.W)
theorem S : ZVal E (fun x => (p x).S) := (ZVal.const _ 1000000).mul (v.R.pow 6)

theorem K (a : Val E i) : ZVal E (fun x => (p x).K (i x)) :=
  (v.S.mul (v.C.mul v.Z)).mul (v.power (v.endRankVal a) (fun _ => endRank_le _ _))

theorem lag (a : Val E i) : ZVal E (fun x => (p x).lag (i x)) :=
  v.S.mul (v.power (v.d.sub (v.endRankVal a)) (fun _ => Nat.sub_le _ _))

theorem left (a : Val E i) : ZVal E (fun x => (p x).left (i x)) := by
  unfold Plan.left
  apply ZVal.prefixSum a
  intro D r j b _
  exact (v.pull r).frame.W.add ((v.pull r).K b)

theorem right (a : Val E i) : ZVal E (fun x => (p x).right (i x)) := (v.left a).add v.frame.W

theorem bottom (a : Val E i) : ZVal E (fun x => (p x).bottom (i x)) := by
  unfold Plan.bottom
  apply ZVal.prefixSum a
  intro D r j b _
  exact ((v.pull r).T.add (v.g.pull r)).add ((v.pull r).V b.succ)

theorem top (a : Val E i) : ZVal E (fun x => (p x).top (i x)) := (v.bottom a).add v.T

theorem probe (a : Val E i) : ZVal E (fun x => (p x).probe (i x)) :=
  (v.left a.succ).sub (v.lag a)

theorem m : ZVal E (fun x => (p x).m) := v.right v.f
theorem ra : ZVal E (fun x => (p x).ra) := v.top v.f
theorem rb : ZVal E (fun x => (p x).rb) := v.top v.f.pred
theorem start : ZVal E (fun x => (p x).start) := v.left (Val.const _ 1)

end GenPlan
end BDR.Lower
