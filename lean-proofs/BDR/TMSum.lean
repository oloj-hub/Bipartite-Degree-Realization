import BDR.TMCompare
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Basic

/-! # Summing bounded families and operating on subsets of finite ordinals -/

open Finset

namespace BDR.Machine

variable {E D : Env} {n : E → ℕ} {l : E → List ℕ}

private theorem sum_le (l : List ℕ) : l.sum ≤ (serial num l).length := by
  induction l <;> simp_all; omega

theorem Series.sum (h : Series E (fun _ => num) l) : Val E (fun i => (l i).sum) := by
  refine h.fold (fun _ t => num t.sum) (Can.zero _) h.can.size ?_ ?_
  · intro i t ht
    rw [num_length]
    exact (sum_le _).trans (serial_suffix _ ht)
  · intro D r x t _ a _ b
    simpa only [List.sum_cons] using (a.nat.add b.nat).can

theorem Val.sumFin (v : Val E n) (f : ∀ i, Fin (n i) → ℕ)
    (body : ∀ {D : Env} (r : Into D E) (x : ∀ i, Fin (n (r i))),
      Val D (fun i => (x i).val) → Val D (fun i => f (r i) (x i))) :
    Val E (fun i => ∑ x, f i x) := by
  have h : Series E (fun _ => num) (fun i => (List.finRange (n i)).map (f i)) :=
    (Series.finRange v).map _ f (fun r x _ => body r x)
  apply h.sum.congr
  intro i
  rw [← List.sum_toFinset (f i) (List.nodup_finRange _)]
  have e : (List.finRange (n i)).toFinset = univ := by ext; simp
  rw [e]

/-- A subset is represented by its characteristic vector. -/
noncomputable def mask {n : ℕ} (s : Finset (Fin n)) : Word := tab (fun j => bit (j ∈ s))

theorem mask_injective {n : ℕ} : Function.Injective (@mask n) := by
  intro s t h
  ext x
  exact bit_inj.mp (congrFun (tab_injective h) x)

variable {s t : ∀ i, Finset (Fin (n i))}

def Mask (E : Env) {n : E → ℕ} (s : ∀ i, Finset (Fin (n i))) : Prop :=
  Can E (fun i => mask (s i))

namespace Mask

theorem can (a : Mask E s) : Can E (fun i => mask (s i)) := a

theorem pull (a : Mask E s) (r : Into D E) : Mask D (fun i => s (r i)) := a.can.pull r

theorem mem (a : Mask E s) {x : ∀ i, Fin (n i)} (hx : Val E (fun i => (x i).val)) :
    Check E (fun i => x i ∈ s i) :=
  Can.tabGet (f := fun i j => bit (j ∈ s i)) a.can hx

theorem make (v : Val E n) (s : ∀ i, Finset (Fin (n i)))
    (body : ∀ {D : Env} (r : Into D E) (x : ∀ i, Fin (n (r i))),
      Val D (fun i => (x i).val) → Check D (fun i => x i ∈ s (r i))) :
    Mask E s := Can.tabulate v (fun i x => bit (x ∈ s i)) body

theorem empty (v : Val E n) : Mask E (fun i => (∅ : Finset (Fin (n i)))) :=
  make v _ (fun _ _ _ => (Check.fixed _ False).iff (by simp))

theorem full (v : Val E n) : Mask E (fun i => (univ : Finset (Fin (n i)))) :=
  make v _ (fun _ _ _ => (Check.fixed _ True).iff (by simp))

theorem eq (a : Mask E s) (b : Mask E t) : Check E (fun i => s i = t i) :=
  (a.can.eq b.can).iff (fun _ => mask_injective.eq_iff)

theorem subset (a : Mask E s) (b : Mask E t) (v : Val E n) :
    Check E (fun i => s i ⊆ t i) :=
  (v.allFin (fun i x => x ∈ s i → x ∈ t i)
    (fun r _ hx => ((a.pull r).mem hx).imp ((b.pull r).mem hx))).iff
      (fun _ => ⟨fun h _ => h _,fun h _ => fun m => h m⟩)

theorem insert (a : Mask E s) (v : Val E n) {x : ∀ i, Fin (n i)}
    (hx : Val E (fun i => (x i).val)) : Mask E (fun i => Insert.insert (x i) (s i)) := by
  apply make v
  intro D r j hj
  exact ((hj.eq (hx.pull r)).or ((a.pull r).mem hj)).iff
    (by intro; simp [Fin.ext_iff])

theorem filter (a : Mask E s) (v : Val E n)
    (P : ∀ i, Fin (n i) → Prop) [∀ i, DecidablePred (P i)]
    (body : ∀ {D : Env} (r : Into D E) (x : ∀ i, Fin (n (r i))),
      Val D (fun i => (x i).val) → Check D (fun i => P (r i) (x i))) :
    Mask E (fun i => (s i).filter (P i)) :=
  make v _ (fun r x hx => (((a.pull r).mem hx).and (body r x hx)).iff (fun _ => mem_filter.symm))

theorem sum (a : Mask E s) (v : Val E n) (f : ∀ i, Fin (n i) → ℕ)
    (body : ∀ {D : Env} (r : Into D E) (x : ∀ i, Fin (n (r i))),
      Val D (fun i => (x i).val) → Val D (fun i => f (r i) (x i))) :
    Val E (fun i => ∑ x ∈ s i, f i x) :=
  (v.sumFin (fun i x => if x ∈ s i then f i x else 0)
    (fun r x hx => ((a.pull r).mem hx).choose (body r x hx) (Val.const _ _))).congr
      (fun i => by rw [sum_ite_mem,univ_inter])

theorem card (a : Mask E s) (v : Val E n) : Val E (fun i => (s i).card) :=
  (a.sum v (fun _ _ => 1) (fun _ _ _ => Val.const _ _)).congr (by simp)

end Mask

end BDR.Machine
