import BDR.TMGradeCapacity
import BDR.Labels

/-! # Generating count, excess and cutoff triples and checking adjacent grades -/

namespace BDR.Machine

def labelWord {n : ℕ} (a : Label n) :=
  pair (num a.1.val) (pair (num a.2.1.val) (num a.2.2.val))

theorem label_injective {n : ℕ} : Function.Injective (@labelWord n) := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
  simpa only [labelWord,pair_eq,num_injective.eq_iff,← Fin.ext_iff,Prod.mk.injEq] using h

variable {E : Env} {n : E → ℕ} {d : ∀ i, Fin (n i) → ℕ}

theorem Degrees.gradeTests (h : Degrees E d) :
    LocalTests E (fun i => tests (d i)) (fun i => @labelWord (n i)) := by
  have g := Pool.fin h.count.succ
  have a := g.prod ((Pool.fin (h.count.pow 2).succ).prod g)
  refine ⟨h.count,a,fun _ => label_injective,?_,?_⟩
  · intro D r i x j hx hv hj
    unfold labelWord at hv
    exact (hv.right.right.nat.finEq hj).iff (fun _ => decide_eq_true_iff.symm)
  · intro D r i x j y hi hx hj hy
    unfold labelWord at hx hy
    have deg := h.pull r
    have ax := hx.left.nat
    have ay := hy.left.nat
    have ex := hx.right.left.nat
    have ey := hy.right.left.nat
    have z := Val.const D 0
    have two := Val.const D 2
    have mult := ((Mask.full deg.count).filter deg.count
      (fun u v => d (r u) v = (j u).val)
      (fun p _ hv => ((deg.pull p).atIndex hv).eq (hj.pull p))).card deg.count
    have top := (hi.finEq (y := fun u => Fin.last (n (r u))) deg.count).imp
      ((ax.eq z).and (ex.eq z))
    have first := (hi.finEq (y := fun _ => 0) z).imp ((two.mul ex).eq deg.sum)
    have adj := (hi.succ.eq hj).imp ((ay.le ax).and
      ((ax.le (ay.add mult)).and (ex.eq (ey.add ax))))
    have lhs := two.mul (((hj.mul hi).add ey).add (deg.excess (Mask.full deg.count) hi))
    have row := (hx.right.right.nat.finEq hj).imp (lhs.le (deg.sum.add (two.mul ex)))
    exact (top.and (first.and (adj.and row))).iff (fun _ => decide_eq_true_iff.symm)

theorem label_default (E : Env) (n : E → ℕ) :
    Can E (fun i => labelWord (default : Label (n i))) := by
  have z := (Val.const E 0).can
  exact z.join (z.join z)

end BDR.Machine
