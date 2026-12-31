import BDR.Lower.WriteScales

/-! # Computing addresses and multiplicities -/
namespace BDR.Lower.GenTree
open BDR.Machine
variable {E : Env} {T : E → Tree} {n i j h : E → ℕ}
          (v : GenTree E T)
include v

theorem loc (a : Val E n) (b : Val E h) (c : Val E j)
    (d : ∀ x, n x + h x ≤ (T x).d) :
    ZVal E (fun x => (T x).loc (n x) (h x) (j x)) := by
  unfold Tree.loc
  apply ZVal.prefixSum b
  intro D r k t u
  exact ZVal.ite ((v.pull r).digit (c.pull r) t (fun x =>
    by have := d (r x); have := u x; omega))
    ((v.pull r).after ((a.pull r).add t).succ
      (fun x => by have := d (r x); have := u x; omega)) (ZVal.const _ 0)

theorem center (a : Val E i) (b : Val E j) :
    ZVal E (fun x => (T x).center (i x) (j x)) :=
  (v.loc (Val.const _ 0) v.depth b (by simp)).add
    (v.spot a (Val.const _ 0) (fun _ => Nat.zero_le _))

theorem factorN (a : Val E n) (d : ∀ x, n x ≤ (T x).d) :
    ZVal E (fun x => (T x).w.N ^ n x) := by
  apply v.walk.N.powVar a (fun x => by have := (T x).w.Nbig; omega)
  simp only [Walk.N,← pow_mul]
  exact v.small_power 20 (fun x => by have := d x; nlinarith)

theorem word (a : Val E i) (b : Val E j) :
    ZVal E (fun x => (T x).word (i x) (j x)) := by
  unfold Tree.word
  apply ZVal.prefixSum v.depth
  intro D r k t u
  have q := v.pull r
  have d := fun x => (u x).le
  exact ((q.bias (a.pull r)).add (ZVal.ite (q.digit (b.pull r) t d) q.Λ q.Λ.minus)).mul
    (q.factorN t d)

theorem tag (a : Val E i) (b : Val E j) :
    ZVal E (fun x => (T x).tag (i x) (j x)) :=
  ((v.walk.g.mul (v.walk.N.pow 3)).mul
    (ZVal.ite (a.rem (Val.const _ 2) (fun _ => by decide)).zero (ZVal.const _ 1)
      (v.factorN v.depth (fun _ => le_rfl)))).mul (v.word a b)

theorem bonus (a : Val E n) (d : ∀ x, n x ≤ (T x).d) :
    ZVal E (fun x => (T x).bonus (n x)) :=
  (((ZVal.const _ 4).mul (v.side a d)).mul (v.tailSum a d)).add
    ((ZVal.const _ 4).mul (v.q a d))

theorem high (a : Val E n) (d : ∀ x, n x ≤ (T x).d) :
    ZVal E (fun x => (T x).high (n x)) := by
  apply (v.bonus a d).div (v.q a d) _ (fun _ => Tree.qpos _ _)
  intro x
  have h := (T x).side_big (n x)
  have p := ((T x).sum_bounds (n x)).1
  have e := (T x).qpos (n x)
  unfold Tree.bonus
  exact add_nonneg (mul_nonneg (by omega) p) (by omega)

theorem low (a : Val E n) (d : ∀ x, n x ≤ (T x).d) :
    ZVal E (fun x => (T x).low (n x)) :=
  ((v.side a d).sub (ZVal.const _ 2)).sub (v.high a d)

theorem rem (a : Val E n) (d : ∀ x, n x ≤ (T x).d) :
    ZVal E (fun x => (T x).rem (n x)) :=
  ((v.bonus a d).sub ((v.q a d).mul (v.high a d))).congr
    (fun x => by have := ((T x).remainder (n x)).2.2; omega)

end BDR.Lower.GenTree
