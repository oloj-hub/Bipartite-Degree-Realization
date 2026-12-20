import BDR.GridBranches
import BDR.GridRoundingDefs

/-!
# Numbering the three branches

Place the common root at zero, followed by the non-root vertices
of the three arms in order. The edge numbered i has child i+1.
The designated root edge has number zero and the anchor is the
last edge of the first arm. The parent map depends only on lengths.
-/

namespace BDR.Sharp.GridBranches

open Finset

variable {n H q T P R x y UX UY : ℕ} {G : MarkedGrid n H q} {A : HeightArray G T}

structure Shape where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : 3 ≤ a
  hb : 2 ≤ b
  hc : 2 ≤ c

namespace Shape

variable (s : Shape)

def size := s.a + s.b + s.c

def parent (i : ℕ) := if i = s.a+1 ∨ i = s.a+s.b+1 then 0 else i-1

theorem earlier (i : ℕ) (hi : 0 < i) : s.parent i < i := by unfold parent; split <;> omega

theorem le (i : ℕ) : s.parent i ≤ i := by unfold parent; split <;> omega

abbrev Vertex := Fin (s.size+1)
abbrev Edge := Fin s.size

def source (e : s.Edge) : s.Vertex :=
  ⟨s.parent (e.val+1), (s.le _).trans_lt e.succ.isLt⟩

def target (e : s.Edge) : s.Vertex := e.succ

def rootEdge : s.Edge := ⟨0, by have := s.ha; unfold size; omega⟩
def anchorEdge : s.Edge := ⟨s.a-1, by have := s.hb; unfold size; omega⟩
def secondEnd : s.Vertex := ⟨s.a+s.b,by unfold size; omega⟩
def thirdEnd : s.Vertex := Fin.last _

theorem root_left : s.source s.rootEdge = 0 := by
  apply Fin.ext
  simp [source,rootEdge,parent]

theorem anchor_left : (s.source s.anchorEdge).val = s.a-1 := by
  have := s.ha
  change s.parent (s.a-1+1) = _
  unfold parent
  split <;> omega

theorem anchor_right : (s.target s.anchorEdge).val = s.a := by
  have := s.ha
  change s.a-1+1 = _
  omega

theorem forward (p : s.Vertex → Prop) (hp : p 0)
    (step : ∀ e, p (s.source e) → p (s.target e)) : ∀ v, p v := by
  rintro ⟨i,hi⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact hp
    | succ j =>
      let e : s.Edge := ⟨j, Nat.lt_of_succ_lt_succ hi⟩
      exact step e (ih _ (s.earlier _ (Nat.succ_pos j)) (s.source e).isLt)

end Shape

namespace Shape

variable (s : Shape)

/-- Only the common root has three children. Every other vertex has
at most one child and one parent. -/
theorem degree (v : s.Vertex) : gridIncident s.source s.target (fun _ => 1) v ≤ 3 := by
  let out := univ.filter fun i => s.source i = v
  let inc := univ.filter fun i => s.target i = v
  have count : gridIncident s.source s.target (fun _ => 1) v = (out.card : ℤ) + inc.card := by
    simp only [gridIncident, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
      mul_one,out,inc]
  rw [count]
  by_cases h : v.val = 0
  · have emp : inc = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have h' : i.val+1 = v.val := congrArg Fin.val (mem_filter.mp hi).2
      omega
    have bound : out.card ≤ ({0,s.a,s.a+s.b} : Finset ℕ).card := by
      apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
      intro i hi
      have h' : s.parent (i.val+1) = v.val := congrArg Fin.val (mem_filter.mp hi).2
      change i.val ∈ ({0,s.a,s.a+s.b} : Finset ℕ)
      simp only [mem_insert,mem_singleton]
      unfold parent at h'
      split at h' <;> omega
    have h₁ := card_insert_le 0 ({s.a,s.a+s.b} : Finset ℕ)
    have h₂ := card_insert_le s.a ({s.a+s.b} : Finset ℕ)
    rw [card_singleton] at h₂
    rw [emp,card_empty]
    omega
  · have only (i : s.Edge) (hi : i ∈ out) : i.val = v.val := by
      have h' : s.parent (i.val+1) = v.val := congrArg Fin.val (mem_filter.mp hi).2
      unfold parent at h'
      split at h' <;> omega
    have outBound : out.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
      Fin.ext ((only i hi).trans (only j hj).symm)
    have incBound : inc.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
      Fin.succ_injective _ ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    omega

/-- Pointwise and adjacent conditions on the raw numerical labels. -/
structure Bounds (T P R : ℕ) (f : ℕ → Raw) : Prop where
  size : s.size ≤ 8*T
  scale : 1000*R ≤ P
  high : ∀ i, i ≤ s.size → i ≠ s.a-1 → i ≠ s.a → (f i).High T P
  edge : ∀ i, 0 < i → i ≤ s.size → (f (s.parent i)).Edge T (f i)
  root : (f 0).Strong T R (f 1)
  anchor : (f (s.a-1)).Strong T R (f s.a)
  low : min (f (s.a-1)).U (f s.a).U = P

end Shape

namespace Test

variable (w : Test A P R x y UX UY)

def shape : Shape :=
  ⟨w.first.len,w.second.len,w.third.len,w.size.1,w.size.2.1,w.size.2.2.1⟩

def label (i : ℕ) :=
  if i ≤ w.first.len then w.first.node i
  else if i ≤ w.first.len+w.second.len then w.second.node (i-w.first.len)
  else w.third.node (i-(w.first.len+w.second.len))

theorem present (i : ℕ) (hi : i ≤ w.shape.size) : (w.label i).Present A := by
  change i ≤ w.first.len+w.second.len+w.third.len at hi
  unfold label
  split
  · exact w.labels.1.present i (by omega)
  split
  · exact w.labels.2.1.present _ (by omega)
  · exact w.labels.2.2.present _ (by omega)

private theorem edge (i : ℕ) (hp : 0 < i) (hi : i ≤ w.shape.size) :
    (w.label (w.shape.parent i)).Edge T (w.label i) := by
  change i ≤ w.first.len+w.second.len+w.third.len at hi
  dsimp only [Shape.parent,shape]
  by_cases fst : i ≤ w.first.len
  · rw [if_neg (by omega),label,if_pos (by omega),label,if_pos fst]
    simpa only [Nat.sub_add_cancel hp] using w.labels.1.edges (i-1) (by omega)
  by_cases snd : i ≤ w.first.len+w.second.len
  · have h := w.labels.2.1.edges (i-w.first.len-1) (by omega)
    rw [show i-w.first.len-1+1 = i-w.first.len by omega] at h
    rw [show w.label i = w.second.node (i-w.first.len) by rw [label,if_neg fst,if_pos snd]]
    by_cases first : i = w.first.len+1
    · rw [if_pos (Or.inl first),label,if_pos (by omega),← w.start.1]
      rw [show i-w.first.len-1 = 0 by omega] at h
      exact h
    · rw [if_neg (by omega),label,if_neg (by omega),if_pos (by omega),
        show i-1-w.first.len = i-w.first.len-1 by omega]
      exact h
  · have h := w.labels.2.2.edges (i-(w.first.len+w.second.len)-1) (by omega)
    rw [show i-(w.first.len+w.second.len)-1+1 = i-(w.first.len+w.second.len) by omega] at h
    rw [show w.label i = w.third.node (i-(w.first.len+w.second.len))
      by rw [label,if_neg fst,if_neg snd]]
    by_cases first : i = w.first.len+w.second.len+1
    · rw [if_pos (Or.inr first),label,if_pos (by omega),← w.start.2]
      rw [show i-(w.first.len+w.second.len)-1 = 0 by omega] at h
      exact h
    · rw [if_neg (by omega),label,if_neg (by omega),if_neg (by omega),
        show i-1-(w.first.len+w.second.len) = i-(w.first.len+w.second.len)-1 by omega]
      exact h

theorem bounds : w.shape.Bounds T P R w.label := by
  have := w.size
  refine ⟨w.size.2.2.2,w.margin,?_,w.edge,?_,?_,?_⟩
  · intro i hi h₁ h₂
    dsimp only [shape,Shape.size] at hi h₁ h₂
    unfold label
    split
    · exact w.high.1 i (by omega)
    split
    · exact w.high.2.1 _ (by omega)
    · exact w.high.2.2 _ (by omega)
  · simpa only [label,if_pos (Nat.zero_le _),if_pos (show 1 ≤ w.first.len by omega)]
      using w.root
  · unfold shape
    simp only [label,if_pos (Nat.sub_le _ _),if_pos le_rfl]
    exact w.anchor.2
  · unfold shape
    simp only [label,if_pos (Nat.sub_le _ _),if_pos le_rfl]
    exact w.anchor.1

theorem root_signs :
    (w.label 0).RootSigns A P R ∨ (w.label 1).RootSigns A P R := by
  have := w.size
  simpa only [label,if_pos (Nat.zero_le _),if_pos (show 1 ≤ w.first.len by omega)]
    using w.signs

theorem terminal_labels :
    (w.label w.shape.secondEnd.val).row = x ∧ (w.label w.shape.thirdEnd.val).row = y ∧
    (w.label w.shape.secondEnd.val).U = UX ∧ (w.label w.shape.thirdEnd.val).U = UY := by
  have := w.size
  have end₂ : w.label w.shape.secondEnd.val = w.second.node w.second.len := by
    change w.label (w.first.len+w.second.len) = _
    rw [label,if_neg (by omega),if_pos le_rfl,Nat.add_sub_cancel_left]
  have end₃ : w.label w.shape.thirdEnd.val = w.third.node w.third.len := by
    change w.label (w.first.len+w.second.len+w.third.len) = _
    rw [label,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
  rw [end₂,end₃]
  exact w.terminals

end Test

end BDR.Sharp.GridBranches
