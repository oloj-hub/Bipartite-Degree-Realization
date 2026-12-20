import BDR.TMAllocations
import BDR.BlockLabel

/-! # Building the block alphabet from the endpoint and allocation lists -/

namespace BDR.Machine
open Sharp

noncomputable def dataWord {n m : ℕ} (x : Data n m) : Word :=
  pair (pair (num x.lo.val) (num x.hi.val))
    (pair (mask x.R) (pair (num x.a.val) (pair (num x.e.val)
      (pair (num x.p.val) (pair (num x.q.val) (pair (num x.L.val) (num x.U.val)))))))

noncomputable def blockWord {n m : ℕ} {d : Fin n → ℕ} (x : BLabel d m) : Word :=
  dataWord x.val

theorem block_injective {n m : ℕ} {d : Fin n → ℕ} :
    Function.Injective (@blockWord n m d) := by
  rintro ⟨⟨_,_,_,_,_,_,_,_,_⟩,_⟩ ⟨⟨_,_,_,_,_,_,_,_,_⟩,_⟩ h
  apply Subtype.ext
  simp only [blockWord,dataWord,pair_eq,num_injective.eq_iff,mask_injective.eq_iff,
    ← Fin.ext_iff] at h
  simp only [Data.mk.injEq]
  exact ⟨h.1.1,h.1.2,h.2⟩

variable {E : Env} {n m : E → ℕ} {d : ∀ i, Fin (n i) → ℕ}

theorem Degrees.vertices (h : Degrees E d) {L U : ∀ i, Grade (n i)}
    (a : Val E (fun i => (L i).val)) (b : Val E (fun i => (U i).val)) :
    Mask E (fun i => Sharp.vertices (d i) (L i) (U i)) :=
  (Mask.full h.count).filter h.count (fun i x => (L i).val ≤ d i x ∧ d i x ≤ (U i).val)
    (fun r _ hx => ((a.pull r).le ((h.pull r).atIndex hx)).and
      (((h.pull r).atIndex hx).le (b.pull r)))

private abbrev Extras {n : ℕ} (d : Fin n → ℕ) (m : ℕ) (x : Grade n × Grade n) :=
  ↥(Sharp.allocations d (Sharp.vertices d x.1 x.2)) × Grade n × Fin (n ^ 2 + 1) ×
    Grade m × Grade m × Grade n × Grade n

private noncomputable def extrasWord {n m : ℕ} {d : Fin n → ℕ} {x : Grade n × Grade n}
    (t : Extras d m x) :=
  prodWord (fun R => mask R.val)
    (prodWord gradeWord (prodWord (fun e => num e.val) (prodWord gradeWord
      (prodWord gradeWord (prodWord gradeWord gradeWord))))) t

theorem Degrees.blocks (h : Degrees E d) (budget : ShortLists E n) (v : Val E m) :
    Pool E (fun i => @blockWord (n i) (m i) (d i)) := by
  have g := Pool.fin h.count.succ
  have b := Pool.fin v.succ
  have tail := g.prod ((Pool.fin (h.count.pow 2).succ).prod (b.prod (b.prod (g.prod g))))
  have p := (g.prod g).sigma (B := fun i x => Extras (d i) (m i) x)
    (fun i x (t : Extras (d i) (m i) x) => extrasWord t) (by
      intro D r x hx
      unfold prodWord at hx
      have a := h.pull r
      exact (a.allocations (budget.pull r) (a.vertices hx.left.nat hx.right.nat)).prod
        (tail.pull r))
  exact p.transfer _ (fun i => (labelEquiv (d i) (m i)).symm)
    (fun i => (labelEquiv (d i) (m i)).symm.bijective) (fun _ _ hx => hx)

theorem block_default (h : Degrees E d) (m : E → ℕ) :
    Can E (fun i => blockWord (default : BLabel (d i) (m i))) := by
  have z := (Val.const E 0).can
  exact (z.join z).join ((Mask.empty h.count).can.join
    (z.join (z.join (z.join (z.join (z.join z))))))

end BDR.Machine
