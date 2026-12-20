import BDR.GridReduction
import BDR.GridMixOrder
import BDR.GridTrial
import BDR.GridMixedBounds

/-! # Ordering a common determinant test

The seven shared parameters are the three arm lengths, the root
correction side, and the three binary exponents P, X and Y. Both
terminal conditions are local to the selected vertex. In particular
the third vertex can supply its own list of separated packet heights.
-/

namespace BDR.Sharp.GridBranches
open GridCommon
variable {n H q T R a a' : ℕ} {G : MarkedGrid n H q}
  {W : Sample G T a} {W' : Sample G T a'}

namespace Trial

noncomputable def side (w : Trial W R) : Bool := by
  classical
  exact decide ((w.f 0).RootSigns W.A w.P R)

theorem side_ok (w : Trial W R) :
    (w.f (if w.side then 0 else 1)).RootSigns W.A w.P R := by
  classical
  simp only [side,decide_eq_true_eq]
  split
  · assumption
  · exact w.signs.resolve_left (by assumption)

private theorem maxLen (w : Trial W R) (ht : 4096 ≤ T) : w.s.size ≤ T^3 := by
  have st : 8 ≤ T^2 := (show 8 ≤ T by omega).trans (Nat.le_self_pow (by decide) _)
  exact w.b.size.trans ((Nat.mul_le_mul_right T st).trans (by rw [← Nat.pow_succ]))

private theorem slack (ht : 4096 ≤ T) : T^3 < T^4 :=
  Nat.pow_lt_pow_right (by omega) (by decide)

noncomputable def code (w : Trial W R) (ht : 4096 ≤ T) (i : Fin 24) : Fin (T^4) := by
  have room := w.room
  have h := w.pmax
  have t := slack ht
  have l := w.maxLen ht
  unfold Shape.size at l
  exact if i = 0 then ⟨w.s.a,by omega⟩ else if i = 1 then ⟨w.s.b,by omega⟩
    else if i = 2 then ⟨w.s.c,by omega⟩ else if i = 3 then ⟨w.P,by omega⟩
    else if i = 4 then ⟨w.X,by omega⟩ else if i = 5 then ⟨w.Y,by omega⟩
    else if w.side then ⟨1,by have := Nat.le_self_pow (by decide : 4 ≠ 0) T; omega⟩
    else ⟨0,by omega⟩

private theorem shape_ext {s t : Shape} (a : s.a = t.a) (b : s.b = t.b) (c : s.c = t.c) :
    s = t := by
  cases s; cases t; congr

theorem decode {w : Trial W R} {v : Trial W' R} {ht : 4096 ≤ T}
    (eq : w.code ht = v.code ht) :
    w.s = v.s ∧ w.P = v.P ∧ w.X = v.X ∧ w.Y = v.Y ∧ w.side = v.side := by
  have h (i : Fin 24) := congrArg Fin.val (congrFun eq i)
  refine ⟨shape_ext (h 0) (h 1) (h 2),h 3,h 4,h 5,?_⟩
  have e := h 6
  unfold code at e
  cases h₁ : w.side <;> cases h₂ : v.side <;> simp [h₁,h₂] at *

def secondNeed (X Y : ℕ) : Demand G T :=
  fun A p => (A.stock p.row).Signs (X-2*T) Y

def thirdNeed (X Y : ℕ) : Demand G T :=
  fun A p => X = Y ∨ (A.stock p.row).Triples (Y-2*T) X p.U ∨
    ∃ τ : Fin (T/30) → ℕ, (∀ i, τ i ≤ 10*T ∧ A.u p.row (τ i) ≤ X) ∧
      ∀ i j, i < j → A.u p.row (τ i) + T ≤ A.u p.row (τ j)

theorem transport (w : Trial W R) (v : Trial W' R) {ht : 4096 ≤ T}
    (eq : w.code ht = v.code ht) :
    Nonempty (Local W v.s v.P R v.side (secondNeed v.X v.Y) (thirdNeed v.X v.Y)) := by
  obtain ⟨s,p,x,y,d⟩ := decode eq
  rw [← s,← p,← x,← y,← d]
  exact ⟨w.f,w.b,w.present,w.side_ok,w.second,w.third⟩

end Trial

theorem mix_trials (ht : 4096 ≤ T) (hq : 2^(3000*T) ≤ q) (hR : T ≤ R)
    {S : Finset ℕ} (many : 2^(9*T) < S.card) (F : ∀ r ∈ S, Sample G T r)
    (w : ∀ r (h : r ∈ S), Trial (F r h) R) :
    ∃ P X Y s, ∃ M : Mixed G T P R s,
      (T*T ≤ 10*X ∧ X+410*R ≤ P ∧ T*T ≤ 10*Y ∧ Y+410*R ≤ P) ∧
      Trial.secondNeed X Y (M.sample s.secondEnd).A (M.label s.secondEnd.val) ∧
      Trial.thirdNeed X Y (M.sample s.thirdEnd).A (M.label s.thirdEnd.val) := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt many)
  let code (r) := if h : r ∈ S then (w r h).code ht else (w a ha).code ht
  obtain ⟨r,hr,B,sub,large,agree⟩ := Ordering.same_code ht many code
  have localTrial (b) (hb : b ∈ B) :=
    (w b (sub hb)).transport (w r hr) (ht := ht) (by
      simpa only [code,dif_pos (sub hb),dif_pos hr] using agree _ hb)
  obtain ⟨M,u,v⟩ := mix ht hq hR large (fun b hb => F b (sub hb))
    (fun b hb => Classical.choice (localTrial b hb))
  exact ⟨_,_,_,_,M,(w r hr).room,u,v⟩

end BDR.Sharp.GridBranches
