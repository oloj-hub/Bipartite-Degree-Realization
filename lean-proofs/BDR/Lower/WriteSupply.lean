import BDR.Lower.ValidBoards

/-! # Enumerating the occurrence groups -/
namespace BDR.Lower
open BDR.Machine

variable {E : Env} {P : E → Prop} {n : E → ℕ}

theorem GenStock.pick {x : E → Stock} [∀ i, Decidable (P i)] (h : Check E P)
    (ok : ∀ {D : Env} (r : Into D E), (∀ i, P (r i)) → GenStock D (fun i => x (r i))) :
    GenStock E (fun i => if P i then x i else 0) :=
  ⟨(Gen.pick (x := fun i => (x i).1) h (fun r a => (ok r a).pins)).congr
      (fun _ => by split <;> rfl),
    (Gen.pick (x := fun i => (x i).2) h (fun r a => (ok r a).free)).congr
      (fun _ => by split <;> rfl)⟩

theorem GenStock.prefixSum (v : Val E n) (f : E → ℕ → Stock)
    (body : ∀ {D : Env} (r : Into D E) (j : D → ℕ), Val D j → (∀ i, j i < n (r i)) →
      GenStock D (fun i => f (r i) (j i))) : GenStock E (fun i => pref (n i) (f i)) :=
  ⟨(Gen.prefixSum v (fun i j => (f i j).1) (fun r j u e => (body r j u e).pins)).congr
      (fun _ => (pref_fst _ _).symm),
    (Gen.prefixSum v (fun i j => (f i j).2) (fun r j u e => (body r j u e).free)).congr
      (fun _ => (pref_snd _ _).symm)⟩

theorem GenStock.pool {x y : E → Stock} (u : GenStock E x) (v : GenStock E y) :
    GenBatch E (fun i => poolOf (x i) (y i)) := ⟨u.pins,v.pins,u.free.add v.free⟩

namespace GenPlan
variable {p : E → Plan} {i : E → ℕ} (v : GenPlan E p)
include v

theorem across (a : Val E i) {y : E → ℤ} (b : ZVal E y) :
    Gen E (fun x => (p x).across (i x) (y x)) :=
  (Gen.rep ((v.K a).sub (v.lag a)) b).add (Gen.rep (v.lag a) (b.add v.g))

theorem stake (a : Val E i) : GenStock E (fun x => (p x).stake (i x)) :=
  (GenStock.fixed (v.probe a)).add
    (GenStock.loose (v.g.sub (ZVal.const _ 1)) (v.probe a))

theorem A (a : Val E i) (h : ∀ x, i x < (p x).f+1) :
    GenJob E (fun x => (p x).J (2*i x)) :=
  v.jobs ⟨id,fun _ => rfl,Can.arg _⟩ _ ((Val.const _ 2).mul a)
    (fun x => by have := h x; dsimp; omega)

theorem B (a : Val E i) (h : ∀ x, i x < (p x).f) :
    GenJob E (fun x => (p x).J (2*i x+1)) :=
  v.jobs ⟨id,fun _ => rfl,Can.arg _⟩ _ ((Val.const _ 2).mul a).succ
    (fun x => by have := h x; dsimp; omega)

theorem ax (a : Val E i) (h : ∀ x, i x < (p x).f+1) :
    GenStock E (fun x => (p x).supplyA.X (i x)) :=
  (v.frame.stockX ((v.V a).add v.half) v.rest (v.A a h).1).shift (v.left a)

theorem ay (a : Val E i) (h : ∀ x, i x < (p x).f+1) :
    GenStock E (fun x => (p x).supplyA.Y (i x)) :=
  ((v.frame.stockY (v.A a h).2).shift ((v.bottom a).add v.half)).add
    (t := fun x => (0,(p x).gapA (i x))) ⟨Gen.zero _,
      Gen.ite (a.lt v.f) (v.across a (v.top a)) (Gen.zero _)⟩

theorem bx (a : Val E i) (h : ∀ x, i x < (p x).f+1) :
    GenStock E (fun x => (p x).supplyB.X (i x)) := by
  simp only [Plan.supplyB]
  apply GenStock.pick ((Val.const _ 0).lt a)
  intro D r e
  have t := v.pull r
  have b := a.pull r
  have q := (t.B b.pred (fun x => by have := e x; have := h (r x); omega)).2
  exact (t.frame.stockX t.half (t.rest.add (t.V b)) q).shift (t.left b)

theorem byCol (a : Val E i) : GenStock E (fun x => (p x).supplyB.Y (i x)) := by
  simp only [Plan.supplyB]
  apply GenStock.add
  · apply GenStock.pick (a.lt v.f)
    intro D r h
    have t := v.pull r
    have b := a.pull r
    exact (t.frame.stockY (t.B b h).1).shift ((t.bottom b).add t.half)
  · exact ⟨Gen.zero _,Gen.ite (((Val.const _ 0).lt a).and (a.lt v.f))
      (v.across a ((v.bottom a).sub v.g)) (Gen.zero _)⟩

theorem ap (a : Val E i) : GenStock E (fun x => (p x).supplyA.P (i x)) := by
  simp only [Plan.supplyA]
  exact GenStock.pick (a.lt v.f) (fun r _ => (v.pull r).stake (a.pull r))

theorem bp (a : Val E i) : GenStock E (fun x => (p x).supplyB.P (i x)) := by
  simp only [Plan.supplyB]
  exact GenStock.pick (((Val.const _ 0).lt a).and (a.lt v.f))
    (fun r _ => (v.pull r).stake (a.pull r))

theorem boards : GenBoards E (fun x => (p x).boards) := by
  have ax := GenStock.prefixSum v.f.succ (fun x => (p x).supplyA.X)
    (fun r _ b hj => (v.pull r).ax b hj)
  have ap := GenStock.prefixSum v.f.succ (fun x => (p x).supplyA.P)
    (fun r _ b _ => (v.pull r).ap b)
  have ay := GenStock.prefixSum v.f.succ (fun x => (p x).supplyA.Y)
    (fun r _ b hj => (v.pull r).ay b hj)
  have bx := GenStock.prefixSum v.f.succ (fun x => (p x).supplyB.X)
    (fun r _ b hj => (v.pull r).bx b hj)
  have bp := GenStock.prefixSum v.f.succ (fun x => (p x).supplyB.P)
    (fun r _ b _ => (v.pull r).bp b)
  have cy := GenStock.prefixSum v.f.succ (fun x => (p x).supplyB.Y)
    (fun r _ b _ => (v.pull r).byCol b)
  exact ⟨((ax.add ap).reflect v.m).pool ((bx.add bp).reflect v.m),
    ay.pool cy,v.ra,v.m,v.rb,v.m.sub v.start,v.g⟩

end GenPlan
end BDR.Lower
