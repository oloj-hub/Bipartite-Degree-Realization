import BDR.Lower.WriteAddresses

/-! # Generating the two stocks for each edge -/
namespace BDR.Lower.GenTree
open BDR.Machine
variable {E : Env} {T : E → Tree} {n i j : E → ℕ} {u : E → ℤ}
          (v : GenTree E T)
include v

theorem atScale (b : Val E i) (w : ZVal E u) (a : Val E n) (d : ∀ x, n x ≤ (T x).d)
    (k : ℤ) : ZVal E (fun x => (T x).atScale (i x) (u x) (n x) k) :=
  (v.spot b a d).add (((v.H.mul w).mul (ZVal.const _ k)).mul (v.q a d))

theorem pinAt (b : Val E i) (w : ZVal E u) (a : Val E n) (d : ∀ x, n x ≤ (T x).d) :
    ZVal E (fun x => (T x).pinAt (i x) (u x) (n x)) :=
  (v.atScale b w a d 4).add ((v.H.mul w).mul (v.rem a d))

theorem markers (b : Val E i) (w : ZVal E u) (a : Val E n) (d : ∀ x, n x ≤ (T x).d) :
    Gen E (fun x => (T x).markers (i x) (u x) (n x)) :=
  (Gen.rep (v.low a d) (v.atScale b w a d 4)).add
    (Gen.rep (v.high a d) (v.atScale b w a d 5))

theorem pins (b : Val E i) (σ : ℤ) (a : Val E n) (d : ∀ x, n x ≤ (T x).d)
    (t : Val E j) : Gen E (fun x => (T x).pins (i x) σ (n x) (j x)) := by
  have u := (ZVal.const E σ).mul (val_eps b)
  have z : ZVal E (fun x => (T x).debit (i x) σ (n x) (j x)) :=
    ZVal.ite a.zero ((ZVal.ite (Check.fixed _ (σ = 1)) (v.walk.adjust b t)
      (ZVal.const _ 0)).sub (v.tag b t)) (ZVal.const _ 0)
  exact (Gen.single ((v.pinAt b u a d).add z)).add
    (Gen.ite a.zero (Gen.zero _) (Gen.single (v.spot b a d)))

theorem slot (b : Val E i) (σ : ℤ) (t : Val E j) :
    Gen E (fun x => (T x).slot (T x).w.len (i x) σ (j x)) :=
  Gen.single (((v.center b t).add (v.tag b t)).add
    ((ZVal.const E σ).mul (v.walk.pay b t)))

theorem deck (f : E → Tree.Fill)
    (body : ∀ {D : Env} (r : Into D E) (k t : D → ℕ), Val D k → Val D t →
      (∀ x, k x ≤ (T (r x)).d) → Gen D (fun x => f (r x) (k x) (t x))) :
    Gen E (fun x => (T x).deck (T x).d 0 (f x)) := by
  unfold Tree.deck
  apply Gen.prefixSum v.depth.succ
  intro D r k a h
  have w := v.pull r
  have d := fun x => Nat.le_of_lt_succ (h x)
  have b := w.depth.sub a
  unfold Tree.layer
  apply Gen.prefixSum (w.two b (fun _ => Nat.sub_le _ _))
  intro C s t j _
  have q := (w.pull s).loc (a.pull s) (b.pull s) j (fun x => by
    have := d (s x)
    omega)
  have l := (((w.two a d).pull s).mul j)
  exact (body (r.thenDo s) _ _ (a.pull s) ((Val.const _ 0).add l) (fun x => d (s x))).shiftBy
    (q.add ((w.before a d).pull s))

theorem stock (a : Val E i) (σ : ℤ) :
    GenStock E (fun x => (T x).stock (i x) σ) := by
  refine ⟨v.deck (fun x => (T x).pins (i x) σ)
    (fun r _ _ k t h => (v.pull r).pins (a.pull r) σ k h t),?_⟩
  exact (v.deck (fun x k _ => (T x).markers (i x) (σ*eps (i x)) k)
      (fun r _ _ k _ h => (v.pull r).markers (a.pull r)
        ((ZVal.const _ σ).mul (val_eps (a.pull r))) k h)).add
    (Gen.prefixSum v.walk.p (fun x => (T x).slot (T x).w.len (i x) σ)
      (fun r _ b _ => (v.pull r).slot (a.pull r) σ b))

theorem jobs : GenChain E (fun x => (T x).w.f) (fun x => (T x).jobs) := by
  intro D r j h _
  exact ⟨(v.pull r).stock h 1,(v.pull r).stock h.succ (-1)⟩

end BDR.Lower.GenTree
