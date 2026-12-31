import BDR.Lower.Plan

/-! # Applying the gap construction at the walk parameters -/
namespace BDR.Lower
open BDR.Machine

namespace Tree
variable (T : Tree)

theorem pin_room : (10*((T.w.f:ℤ)+1)*(T.P+10))^2 < T.w.g := by
  have b := T.w.base
  unfold Walk.last at b
  have h : 10*((T.w.f:ℤ)+1)*(T.P+10) ≤ 50*T.w.B^2 := by
    unfold P
    linarith only [mul_le_mul (show (T.w.f:ℤ)+1 ≤ T.w.B by omega)
      (show 4*(T.w.p:ℤ)+10 ≤ 5*T.w.B by omega) (by omega) T.w.pos.le]
  have p := mul_self_le_mul_self (show 0 ≤ 10*((T.w.f:ℤ)+1)*(T.P+10) by unfold P; positivity) h
  have m := T.w.expand 4
  have n := T.w.expand 5
  have u := T.w.powers (by decide : 6 ≤ 10)
  have t := pow_pos T.w.pos 4
  norm_num only [show (4:ℕ)+1=5 from rfl,show (5:ℕ)+1=6 from rfl] at m n
  unfold Walk.g
  linarith only [p,m,n,u,t]

theorem space_ratio : 100000000*((T.w.f:ℤ)+1)*(T.w.g+1) ≤ T.w.N := by
  have b := T.w.base
  unfold Walk.last at b
  have g := T.w.unit
  have h := mul_le_mul (show (T.w.f:ℤ)+1 ≤ T.w.B by omega)
    (show T.w.g+1 ≤ 2*T.w.g by omega) (by omega) T.w.pos.le
  unfold Walk.g at *
  linarith only [h,(show 1000*T.w.B^11 ≤ T.w.B^12 from T.w.expand 11),
    (show 1000*T.w.B^12 ≤ T.w.B^13 from T.w.expand 12),
    (show 1000*T.w.B^13 ≤ T.w.B^14 from T.w.expand 13),T.w.cap (by decide : 14 ≤ 19),
    pow_pos T.w.pos 11]

def plan (h : T.w.f = 2^T.d) : Plan :=
  ⟨T.w.f,T.d,T.w.g,T.L,T.P,T.w.N,T.jobs,T.chain,h,T.pin_room,T.space_ratio⟩

end Tree

def blueprint (i : Source) := (tree i).plan (problem_size i).1

theorem blueprint_forward (i : Source) (h : satisfiable i.2) :
    feasible (blueprint i).f (blueprint i).L (blueprint i).J 0 :=
  (tree i).forward ((problem_iff i).mpr h)

theorem blueprint_backward (i : Source)
    (h : feasible (blueprint i).f (blueprint i).L (blueprint i).J (blueprint i).g) :
    satisfiable i.2 := (problem_iff i).mp ((tree i).backward h)

structure GenPlan (E : Env) (p : E → Plan) : Prop where
  f : Val E (fun x => (p x).f)
  d : Val E (fun x => (p x).d)
  g : ZVal E (fun x => (p x).g)
  L : ZVal E (fun x => (p x).L)
  Z : ZVal E (fun x => (p x).Z)
  size : Small E (fun x => ((p x).Z^(p x).d).toNat)
  two : Small E (fun x => 2^(p x).d)
  jobs : GenChain E (fun x => (p x).f) (fun x => (p x).J)

theorem gen_blueprint : GenPlan source blueprint :=
  ⟨tree_gen.walk.f,tree_gen.depth,tree_gen.walk.g,tree_gen.L,tree_gen.walk.N,
    (tree_gen.factorN tree_gen.depth (fun _ => le_rfl)).pos.small,
    (tree_gen.two tree_gen.depth (fun _ => le_rfl)).small,tree_gen.jobs⟩

namespace GenPlan
variable {E D : Env} {p : E → Plan}

theorem pull (a : GenPlan E p) (r : Into D E) : GenPlan D (fun x => p (r x)) :=
  ⟨a.f.pull r,a.d.pull r,a.g.pull r,a.L.pull r,a.Z.pull r,r.small a.size,r.small a.two,
    fun s => a.jobs (r.thenDo s)⟩

theorem F (a : GenPlan E p) : ZVal E (fun x => (p x).F) :=
  (ZVal.nat a.f).add (ZVal.const _ 1)

theorem frame (a : GenPlan E p) : GenGuard E (fun x => (p x).frame) :=
  ⟨a.L,(ZVal.const _ 100).mul (a.F.mul (a.L.pow 2))⟩

theorem half (a : GenPlan E p) : ZVal E (fun x => (p x).half) :=
  (ZVal.const _ 1000).mul (a.frame.U.pow 2)
theorem T (a : GenPlan E p) : ZVal E (fun x => (p x).T) := (ZVal.const _ 2).mul a.half
theorem W (a : GenPlan E p) : ZVal E (fun x => (p x).W) := (ZVal.const _ 100).mul a.T
theorem rest (a : GenPlan E p) : ZVal E (fun x => (p x).rest) := a.half.sub a.frame.H

end GenPlan
end BDR.Lower
