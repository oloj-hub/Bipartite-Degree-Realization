import BDR.TMStatus

/-! # Generating every table entry by validating short codes -/

namespace BDR.Machine
open Entry

noncomputable def entryWord {m k : ℕ} {A : Type} [Inhabited A] (e : A → Word)
    (s : Entry m A k) : Word :=
  pair (mask s.U) (pair (mask s.W) (tab (fun x => e (Tests.read s x))))

private def entriesOf {m k : ℕ} {A : Type} [Inhabited A] (c : Code m A k) :=
  (build k (processed c) (visible c) (label c)).toList

private theorem covers {m k : ℕ} {A : Type} [Inhabited A] (s : Entry m A k) :
    s ∈ entriesOf s.encode := by
  classical
  have h := decode_encode s
  unfold decode at h
  unfold entriesOf
  split at h
  · rename_i t ht
    rw [ht]
    split at h
    · rw [Option.some.inj h]; simp
    · contradiction
  · contradiction

private def boundary {m : ℕ} (U W : Finset (Grade m)) :=
  ∀ x ∈ U, ∀ y : Grade m, (x.val + 1 = y.val ∨ y.val + 1 = x.val) → y ∉ U → x ∈ W

open scoped Classical in
private theorem build_result {m k : ℕ} {A : Type} [Inhabited A] (e : A → Word)
    (U W : Finset (Grade m)) (f : Grade m → A) :
    serial (entryWord e) (build k U W f).toList =
    (if W ⊆ U ∧ W.card ≤ k ∧ boundary U W then
      pair (pair (mask U) (pair (mask W)
        (tab (fun x => if x ∈ W then e (f x) else e default)))) [] else []) := by
  classical
  unfold build boundary
  split <;> rename_i hu
  · split <;> rename_i hk
    · split <;> rename_i hb
      · rw [if_pos ⟨hu,hk,hb⟩]
        simp only [Option.toList_some,serial_cons,serial_nil,entryWord]
        congr 4
        funext x
        unfold Tests.read
        split <;> simp_all
      · simp [hb]
    · simp [hk]
  · simp [hu]

variable {E : Env} {m k : E → ℕ} {A : E → Type} {e : ∀ i, A i → Word}
  [∀ i, Inhabited (A i)]

private theorem boundaryCheck (v : Val E m)
    {U W : ∀ i, Finset (Grade (m i))} (u : Mask E U) (w : Mask E W) :
    Check E (fun i => boundary (U i) (W i)) := by
  unfold boundary
  apply v.succ.allFin
  intro D r x hx
  apply ((u.pull r).mem hx).imp
  apply (v.pull r).succ.allFin
  intro F p y hy
  exact (((hx.pull p).succ.eq hy).or (hy.succ.eq (hx.pull p))).imp
    ((((u.pull r).pull p).mem hy).not.imp (((w.pull r).mem hx).pull p))

theorem HasCode.entries {c : ∀ i, Entry.Code (m i) (A i) (k i)} (h : HasCode E e c)
    (vm : Val E m) (vk : Val E k) (deflt : Can E (fun i => e i default)) :
    Series E (fun i => entryWord (e i)) (fun i => entriesOf (c i)) := by
  classical
  have u := h.processed vm vk deflt
  have w := h.visible vm vk
  have b := (w.subset u vm.succ).and (((w.card vm.succ).le vk).and (boundaryCheck vm u w))
  have t := Can.tabulate vm.succ
    (fun i x => if x ∈ Entry.visible (c i) then e i (Entry.label (c i) x) else e i default)
    (fun r x hx => ((w.pull r).mem hx).ite
      ((h.pull r).label (vk.pull r) (deflt.pull r) hx) (deflt.pull r))
  unfold Series entriesOf
  apply (b.ite ((u.can.join (w.can.join t)).join (Can.zero E)) (Can.zero E)).congr
  intro i
  exact (build_result _ _ _ _).symm

theorem Pool.entries [∀ i, Fintype (A i)] (a : Pool E e) (vm : Val E m) (vk : Val E k)
    (deflt : Can E (fun i => e i default))
    (bound : Small E (fun i => Fintype.card (Entry.Code (m i) (A i) (k i)))) :
    ∃ l : ∀ i, List (Entry (m i) (A i) (k i)),
      Series E (fun i => entryWord (e i)) l ∧ ∀ i x, x ∈ l i := by
  obtain ⟨l,s,_,all⟩ := a.codes vm vk bound
  refine ⟨_,s.flatMap (B := fun i => Entry (m i) (A i) (k i))
    (fun i => entryWord (e i)) (fun _ => entriesOf)
    (fun r x _ h => HasCode.entries h (vm.pull r) (vk.pull r) (deflt.pull r)),?_⟩
  intro i x
  exact List.mem_flatMap.mpr ⟨x.encode,all _ _,covers x⟩

end BDR.Machine
