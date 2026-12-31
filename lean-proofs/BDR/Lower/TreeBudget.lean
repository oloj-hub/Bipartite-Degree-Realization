import BDR.Lower.CoreBackward

/-!
# The size of the construction

For an input of length s the walk has polynomial size and its tree
has depth O(log s). Each scale increases by a factor bounded by a
polynomial raised to the depth. Over all levels the exponent is
quadratic in the depth, giving a cubic logarithm in the time bound.
-/
namespace BDR.Lower
open BDR.Machine

/-- A polynomial in s is bounded by an exponential in twice the
integer logarithm of s+2, with a constant in the exponent. -/
theorem log_bound {n : Source → ℕ} (h : Small plain n) :
    ∃ k : ℕ, ∀ i, n i ≤ 2^(k*Nat.log 2 ((tape i).length+2)) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k*2,fun i => ?_⟩
  let s := (tape i).length+2
  have l : 1 ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (by unfold s; omega)
  have e := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
  have p : s ≤ 2^(2*Nat.log 2 s) := e.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  apply (hk i).trans
  apply (Nat.pow_le_pow_left p k).trans_eq
  rw [← pow_mul,mul_comm _ k,← mul_assoc]

theorem depth_power {n : Source → ℕ} (h : Small plain n) (c : ℕ) :
    Small source (fun i => n i ^ (c*(depth i+1)^2)) := by
  obtain ⟨b,hb⟩ := log_bound h
  obtain ⟨d,hd⟩ := log_bound base_size
  refine ⟨b*c*(d+1)^2,fun i => ?_⟩
  let l := Nat.log 2 ((tape i).length+2)
  have a : depth i ≤ d*l := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hd i)
  have v : 1 ≤ l := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  have m : depth i+1 ≤ (d+1)*l := by rw [add_mul]; omega
  apply (Nat.pow_le_pow_left (hb i) _).trans
  apply le_trans _ (Nat.pow_le_pow_left (show 2^(l^3) ≤ source.base i+2 from Nat.le_add_right _ _) _)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ b*l*(c*((d+1)*l)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left m _))
    _ = _ := by ring

def tree (i : Source) : Tree :=
  ⟨problem i,depth i,problem_valid i,(problem_size i).2⟩

theorem small_base : Small plain (fun i => (tree i).w.B.toNat) := by
  apply ((Poly.const 100).mul (((((Poly.const 2).mul base_size).add
    (Poly.const 1)).add base_size).add (Poly.const 10))).mono
  intro i
  simp only [tree,Walk.B,Walk.last,(problem_size i).1,(problem_size i).2]
  omega

theorem tree_powers (c : ℕ) : Small source
    (fun i => ((tree i).w.B^(c*((tree i).d+1)^2)).toNat) := by
  apply (depth_power small_base c).mono
  intro i
  apply Int.toNat_le.mpr
  rw [Nat.cast_pow,Int.toNat_of_nonneg (tree i).w.pos.le]
  exact le_rfl

/-- Uniform information needed by a generator, also inside its loops. -/
structure GenTree (E : Env) (T : E → Tree) : Prop where
  walk : GenWalk E (fun x => (T x).w)
  depth : Val E (fun x => (T x).d)
  powers : ∀ c : ℕ, Small E (fun x => ((T x).w.B^(c*((T x).d+1)^2)).toNat)

theorem tree_gen : GenTree source tree := ⟨problem_gen,depth_val,tree_powers⟩

namespace GenTree
variable {E D : Env} {T : E → Tree} {j : E → ℕ}

theorem pull (v : GenTree E T) (r : Into D E) : GenTree D (fun x => T (r x)) :=
  ⟨v.walk.pull r,v.depth.pull r,fun c => r.small (v.powers c)⟩

theorem small_power (v : GenTree E T) (c : ℕ) (e : ∀ x, j x ≤ c*((T x).d+1)^2) :
    Small E (fun x => ((T x).w.B ^ j x).toNat) :=
  (v.powers c).mono (fun x => Int.toNat_le_toNat ((T x).w.powers (e x)))

theorem H (v : GenTree E T) : ZVal E (fun x => (T x).H) := by
  apply v.walk.g.mul
  apply v.walk.N.powVar (((Val.const _ 2).mul v.depth).add (Val.const _ 10))
    (fun x => by have := (T x).w.Nbig; omega)
  simp only [Walk.N,← pow_mul]
  apply v.small_power 200
  intro x
  nlinarith

theorem A (v : GenTree E T) : ZVal E (fun x => (T x).A) := v.H.pow 2

theorem scales (v : GenTree E T) :
    Small E (fun x => ((T x).A ^ (T x).d).toNat) := by
  simp only [Tree.A,Tree.H,Walk.g,Walk.N,← pow_mul,← pow_add]
  apply v.small_power 500
  intro x
  nlinarith

end GenTree
end BDR.Lower
