import BDR.GridMixed
import BDR.GridMany

/-! # Mixing the three arms

A primary type is a triple of integers. Along each edge, the type at
the child agrees with the type used to test the edge at the parent.
This transfers the edge inequalities, including the two special edges.
Terminal stocks remain at the representatives that supply them.
-/
open Finset
namespace BDR.Sharp.GridBranches

variable {n H q T P R a : ℕ} {G : MarkedGrid n H q} {s : Shape}

theorem Shape.Bounds.count_ge {f : ℕ → Raw} (b : s.Bounds T P R f)
    (hR : T ≤ R) (v : s.Vertex) : T ≤ (f v.val).N := by
  have := b.scale
  have lo := b.low
  obtain ⟨lo₁,lo₂⟩ := le_min_iff.mp lo.ge
  have ⟨k,l⟩ := b.anchor
  by_cases left : v.val = s.a-1
  · rw [left]; omega
  by_cases right : v.val = s.a
  · rw [right]; omega
  have := (b.high v.val (Nat.le_of_lt_succ v.isLt) left right).2
  omega

private def tag (T : ℕ) (ht : 4096 ≤ T) (p : Raw) : Ordering.PrimaryTag T :=
  (⟨p.row%T^5, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩,
   ⟨p.U%(T^3+2),Nat.mod_lt _ (by omega)⟩,⟨p.N%(T^3+2),Nat.mod_lt _ (by omega)⟩)

private theorem tag_eq {p q : Raw} {A B : HeightArray G T} {ht : 4096 ≤ T}
    (i : p.Present A) (j : q.Present B) (h : tag T ht p = tag T ht q) : p = q := by
  obtain ⟨i₁,i₂,i₃,_⟩ := i
  obtain ⟨j₁,j₂,j₃,_⟩ := j
  simp only [tag,Prod.mk.injEq,Fin.mk.injEq,Nat.mod_eq_of_lt i₁,Nat.mod_eq_of_lt j₁,
    Nat.mod_eq_of_lt (by omega : p.U < T^3+2),Nat.mod_eq_of_lt (by omega : q.U < T^3+2),
    Nat.mod_eq_of_lt (by omega : p.N < T^3+2),Nat.mod_eq_of_lt (by omega : q.N < T^3+2)] at h
  cases p; cases q
  simp_all only

/-- The two terminal conditions can depend on the full local stock. -/
abbrev Demand (G : MarkedGrid n H q) (T : ℕ) := HeightArray G T → Raw → Prop

structure Local (W : Sample G T a) (s : Shape) (P R : ℕ) (side : Bool)
    (D E : Demand G T) where
  f : ℕ → Raw
  b : s.Bounds T P R f
  present : ∀ i, i ≤ s.size → (f i).Present W.A
  signs : (f (if side then 0 else 1)).RootSigns W.A P R
  second : D W.A (f s.secondEnd.val)
  third : E W.A (f s.thirdEnd.val)

variable {S : Finset ℕ} {side : Bool} {D E : Demand G T}

theorem mix (ht : 4096 ≤ T) (hq : 2^(3000*T) ≤ q) (hR : T ≤ R)
    (many : 2^(8*T) < S.card) (F : ∀ r ∈ S, Sample G T r)
    (W : ∀ r (h : r ∈ S), Local (F r h) s P R side D E) :
    ∃ M : Mixed G T P R s,
      D (M.sample s.secondEnd).A (M.label s.secondEnd.val) ∧
      E (M.sample s.thirdEnd).A (M.label s.thirdEnd.val) := by
  classical
  obtain ⟨r,hr⟩ := card_pos.mp ((Nat.zero_le _).trans_lt many)
  let L (i r : ℕ) := if h : r ∈ S then (W r h).f i else (⟨0,0,0⟩ : Raw)
  have leq (i) (r) (h : r ∈ S) : L i r = (W r h).f i := dif_pos h
  let before (i r : ℕ) := decide ((L (s.parent i) r).row < (L i r).row)
  have size := (W r hr).b.size
  obtain ⟨f,inj,good,_⟩ := Ordering.order_many (s := 0) ht many
    (show s.size+1 ≤ 10*T+1 by omega) (by omega)
    (fun i r => tag T ht (L i r)) s.parent before (fun _ _ => ∅)
    (fun i _ => s.le i) (fun i _ => s.earlier i) (fun _ _ => Nat.zero_le _)
  have mem (i) (hi : i ≤ s.size) : f i ∈ S := (good i (by omega)).1
  let g (i) := L i (f i)
  have geq (i) (hi : i ≤ s.size) : g i = (W _ (mem i hi)).f i := leq _ _ _
  have present (i) (hi : i ≤ s.size) : (g i).Present (F _ (mem i hi)).A :=
    (geq i hi).symm ▸ (W _ (mem i hi)).present _ hi
  have agree (i) (hi : i ≤ s.size) :
      g i = (W _ (mem (s.parent i) ((s.le _).trans hi))).f i := by
    have k : tag T ht (g i) = tag T ht (L i (f (s.parent i))) := (good i (by omega)).2.1
    rw [leq _ _ (mem (s.parent i) ((s.le _).trans hi))] at k
    exact tag_eq (present i hi) ((W _ (mem _ ((s.le _).trans hi))).present i hi) k
  have ha := s.ha
  have ha' : s.a ≤ s.size := by unfold Shape.size; omega
  have par₁ : s.parent 1 = 0 := by unfold Shape.parent; split <;> omega
  have par₂ : s.parent s.a = s.a-1 := by unfold Shape.parent; split <;> omega
  have step (i j) (hi : i ≤ s.size) (hj : j ≤ s.size) (p : s.parent i = j) :
      g i = (W _ (mem j hj)).f i := by
    subst j
    exact agree i hi
  have e₁ := step 1 0 (by omega) (by omega) par₁
  have e₂ := step s.a (s.a-1) ha' (by omega) par₂
  have bounds : s.Bounds T P R g := by
    refine ⟨size,(W r hr).b.scale,?_,?_,?_,?_,?_⟩
    · intro i hi h₁ h₂
      rw [geq i hi]
      exact (W _ _).b.high i hi h₁ h₂
    · intro i hp hi
      rw [agree i hi,geq (s.parent i) ((s.le _).trans hi)]
      exact (W _ _).b.edge _ hp hi
    · rw [geq 0 (by omega),e₁]; exact (W _ _).b.root
    · rw [geq _ (by omega : s.a-1 ≤ s.size),e₂]; exact (W _ _).b.anchor
    · rw [geq _ (by omega : s.a-1 ≤ s.size),e₂]; exact (W _ _).b.low
  let J (v : s.Vertex) := F (f v.val) (mem _ (Nat.le_of_lt_succ v.isLt))
  have group (v : s.Vertex) : ∃ p N, 2^(g v.val).U ≤ p ∧ p ≤ 2^(T/10)*2^(g v.val).U ∧
      2^(g v.val).N ≤ 2^(T/10)*N ∧ Frame G (superVisit T (f v.val) (g v.val).row)
       ((J v).R.panelLo (g v.val).row) ((J v).R.panelHi (g v.val).row) p N := by
    have valid : (g v.val).Present (J v).A := present _ (Nat.le_of_lt_succ v.isLt)
    obtain ⟨row,u,m,primary⟩ := valid
    rw [(J v).root] at primary
    exact (J v).R.frame ht (J v).A.size (J v).A.rows hq row (u.trans (by omega))
      (bounds.count_ge hR v) (m.trans (by omega)) primary
  choose p N pLo pHi count frame using group
  refine ⟨⟨g,bounds,p,N,fun v => f v.val,J,fun v => present _ (Nat.le_of_lt_succ v.isLt),
    ?_,frame,?_,?_,fun v => ⟨pLo v,pHi v⟩,count⟩,?_,?_⟩
  · cases side
    · right
      rw [geq 1 (by omega)]
      exact (W _ (mem 1 (by omega))).signs
    · left
      rw [geq 0 (by omega)]
      exact (W _ (mem 0 (by omega))).signs
  · intro v w ne
    exact superVisit_separated _ _ _ fun h =>
      ne (Fin.ext (inj (mem_range.mpr v.isLt) (mem_range.mpr w.isLt) h))
  · intro e
    let i := e.val+1
    have hi : i ≤ s.size := e.isLt
    have pos : 0 < i := Nat.succ_pos _
    have h := (good i (by omega)).2.2 (s.earlier _ pos)
    have eq : L i (f (s.parent i)) = g i :=
      (leq i _ (mem _ ((s.le _).trans hi))).trans (agree i hi).symm
    simp only [before,eq,← show g (s.parent i) = L (s.parent i) (f (s.parent i)) by rfl,
      decide_eq_true_eq] at h
    change (superVisit T (f (s.parent i)) (g (s.parent i)).row).Edge
        (superVisit T (f i) (g i).row) ∨
      (superVisit T (f i) (g i).row).Edge (superVisit T (f (s.parent i)) (g (s.parent i)).row)
    rcases (bounds.edge i pos hi).1 with a|a
    · rw [if_pos (show (g (s.parent i)).row < (g i).row by omega)] at h
      left
      rw [← a]
      exact superVisit_edge _ _ h
    · rw [if_neg (show ¬ (g (s.parent i)).row < (g i).row by omega)] at h
      right
      rw [← a]
      exact superVisit_edge _ _ h
  · change D (J s.secondEnd).A (g s.secondEnd.val)
    rw [geq _ (Nat.le_of_lt_succ s.secondEnd.isLt)]
    exact (W _ (mem _ (Nat.le_of_lt_succ s.secondEnd.isLt))).second
  · change E (J s.thirdEnd).A (g s.thirdEnd.val)
    rw [geq _ (Nat.le_of_lt_succ s.thirdEnd.isLt)]
    exact (W _ (mem _ (Nat.le_of_lt_succ s.thirdEnd.isLt))).third

end BDR.Sharp.GridBranches
