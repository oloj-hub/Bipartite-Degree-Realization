import BDR.Lower.Recurrence

/-! # Computing the scale recurrence and the tree intervals -/
namespace BDR.Lower.GenTree
open BDR.Machine
variable {E : Env} {T : E → Tree} {n i : E → ℕ}

theorem two (a : Val E n) (h : ∀ x, n x ≤ (T x).d) (v : GenTree E T) :
    Val E (fun x => 2^n x) :=
  (Val.const _ 2).powVar a (fun _ => by decide)
    (v.walk.p.small.mono (fun x => by
      rw [(T x).depth]
      exact Nat.pow_le_pow_right (by decide) (h x)))

theorem digit {j : E → ℕ} (a : Val E j) (b : Val E n) (h : ∀ x, n x ≤ (T x).d)
    (v : GenTree E T) : Check E (fun x => (j x).testBit (n x) = true) := by
  have d := v.two b h
  exact (((a.quot d (fun _ => by positivity)).rem (Val.const _ 2)
    (fun _ => by decide)).eq (Val.const _ 1)).iff (fun _ => by
      rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq])

theorem q (a : Val E n) (h : ∀ x, n x ≤ (T x).d) (v : GenTree E T) :
    ZVal E (fun x => (T x).q (n x)) := by
  exact recurrence v.A a (fun x => (T x).large)
    (v.scales.mono (fun x => Int.toNat_le_toNat
      (pow_le_pow_right₀ (by have := (T x).large; omega) (h x))))

theorem tailSum (a : Val E n) (h : ∀ x, n x ≤ (T x).d) (v : GenTree E T) :
    ZVal E (fun x => (T x).tailSum (n x)) :=
  ZVal.prefixSum a (fun x => (T x).q)
    (fun r _ b hb => (v.pull r).q b (fun x => (hb x).le.trans (h _)))

theorem span (a : Val E n) (h : ∀ x, n x ≤ (T x).d) (v : GenTree E T) :
    ZVal E (fun x => (T x).span (n x)) :=
  ((v.tailSum a h).add (v.q a h)).congr (fun _ => (Tree.span_eq _ _).symm)

variable (v : GenTree E T)
include v

theorem Λ : ZVal E (fun x => (T x).Λ) := v.walk.base.pow 4

theorem bias (b : Val E i) : ZVal E (fun x => (T x).bias (i x)) :=
  (val_eps b).mul ((ZVal.const _ 8).mul
    (((ZVal.nat v.walk.last).add (ZVal.const _ 1)).sub (ZVal.nat b)))

theorem half (a : Val E n) (h : ∀ x, n x ≤ (T x).d) :
    ZVal E (fun x => (T x).half (n x)) := v.Λ.mul ((v.q a h).sub (v.tailSum a h))

theorem side (a : Val E n) (h : ∀ x, n x ≤ (T x).d) :
    ZVal E (fun x => (T x).side (n x)) := ((ZVal.const _ 2).mul v.H).mul (v.half a h)

theorem before (a : Val E n) (h : ∀ x, n x ≤ (T x).d) :
    ZVal E (fun x => (T x).before (n x)) :=
  (((ZVal.const _ 2).mul v.H).mul v.Λ).mul (v.tailSum a h)

theorem after (a : Val E n) (h : ∀ x, n x ≤ (T x).d) :
    ZVal E (fun x => (T x).after (n x)) :=
  (((ZVal.const _ 2).mul v.H).mul v.Λ).mul (v.q a h)

theorem L : ZVal E (fun x => (T x).L) :=
  (((ZVal.const _ 2).mul v.H).mul v.Λ).mul (v.span v.depth (fun _ => le_rfl))

theorem P : ZVal E (fun x => (T x).P) := (ZVal.const _ 4).mul (ZVal.nat v.walk.p)

theorem spot (b : Val E i) (a : Val E n) (h : ∀ x, n x ≤ (T x).d) :
    ZVal E (fun x => (T x).spot (i x) (n x)) :=
  v.H.mul ((v.half a h).sub ((v.bias b).mul (v.span a h)))

end BDR.Lower.GenTree
