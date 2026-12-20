import BDR.MarkedSupply
import BDR.VisitGeometry
import BDR.VisitChange
import BDR.VisitSwap
import BDR.VisitCompare
import BDR.VisitPotential

/-! A balanced exchange would preserve the old comparison path and
strictly increase the potential of a maximizing split. -/
namespace BDR.Sharp
open Finset Exchange

theorem no_exchange {n h q : ℕ} {G : Raw n h q} {d : ℕ → ℕ} {R S : Finset ℕ}
    {X : ℕ → Bool} {f g : ℕ → ℕ → ℕ} {ι : Type*} [LinearOrder ι] {x y : ι → ℕ} {M : ℤ}
    (C : G.ContactData n d R S X f g) (B : OrderedGrid.Grid.Brackets h (4*(q+2)) d R S f g)
    (path : OrderedGrid.Grid.OnPath h (4*(q+2)) f g x y)
    (best : Exchange.BestAlong n M (R.val.map d) (S.val.map d) x y)
    (K : MarkedGrid n h q) (marks : ∀ i j, K.mark i j = G.lo i (4*j+4))
    (up : ∀ i, K.up i = S) (down : ∀ i, K.down i = R) (pos : K.pos = G.pos)
    (ex : K.HasExchange) : False := by
  obtain ⟨V,z,ne,interior,separated,edges,real⟩ := ex
  let gain := MarkedGrid.incident V z
  have positive (w) (hw : w ∈ V) : 0 < gain w := (real w hw).1
  have chooseP (w) : ∃ p : GridSelection, w ∈ V → K.Realizes w p (gain w) := by
    by_cases hw : w ∈ V
    · obtain ⟨p,hp⟩ := (real w hw).2
      exact ⟨p,fun _ => hp⟩
    · exact ⟨⟨∅,∅,rfl⟩,fun h => (hw h).elim⟩
  choose p hp using chooseP
  unfold MarkedGrid.Realizes at hp
  simp only [marks, up, down, pos] at hp
  have chosen (w) (hw : w ∈ V) := visit_change C (interior w hw)
    (hp w hw).1 (hp w hw).2.1 (hp w hw).2.2
  have change (w) (hw : w ∈ V) := (chosen w hw).1
  have inside (w) (hw : w ∈ V) : (p w).up ⊆ S ∧ (p w).down ⊆ R :=
    ⟨(hp w hw).1.1, (hp w hw).1.2.1⟩
  have disj (w) (hw : w ∈ V) (v) (hv : v ∈ V) (hne : w ≠ v) :
      Disjoint ((p w).up ∪ (p w).down) ((p v).up ∪ (p v).down) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have := (chosen w hw).2 a ha
    have := (chosen v hv).2 a hb
    have := visit_disjoint C (interior w hw) (interior v hv) (separated w hw v hv hne)
    omega
  obtain ⟨A,D,parts,ha,hd⟩ := visit_swap (d := d) inside disj
  have corners (w) (hw : w ∈ V) (v) (hv : v ∈ V) (he : 0 < z w v) :=
    visit_corners C path (interior w hw) (interior v hv) (edges w hw v hv he)
  have zero : (∑ w ∈ V, delta d (p w) 0) = 0 :=
    (sum_congr rfl fun w hw => (change w hw).before 0 (Nat.zero_le _)).trans
      (visit_balance positive corners)
  have ok : Feasible M x y A D := by
    have h₁ := ha 0
    have h₂ := hd 0
    rw [zero, excess_zero, excess_zero] at h₁ h₂
    obtain ⟨a,b,c⟩ := best.ok
    refine ⟨by omega,by omega,?_⟩
    intro i
    have h := visit_compare path.dec path.inc positive change corners i
    have h' := c i
    have := ha (x i)
    have := hd (y i)
    unfold slack at h' ⊢
    omega
  apply (best.best A D parts ok).not_gt
  refine visit_potential ne positive ?_ change ?_ ha hd
  · intro w hw
    obtain ⟨_,hr,_,hl,hu⟩ := interior w hw
    have ub := C.tokens.bound w.row (w.start + w.len - 1) (by omega)
      (by unfold GridVisit.start GridVisit.len; omega)
    rw [Nat.sub_add_cancel (by unfold GridVisit.len; omega)] at ub
    unfold vhi OrderedGrid.Grid.high
    split <;> omega
  · intro w hw a hl hu
    obtain ⟨h₀,hr,hl',hle,hu'⟩ := interior w hw
    have sign := C.sign B (w.row-1) w.start w.len a (by omega)
      (by unfold GridVisit.start; omega) (by unfold GridVisit.len; omega)
      (by unfold GridVisit.start GridVisit.len; omega)
    rw [Nat.sub_add_cancel h₀] at sign
    exact sign hl hu

end BDR.Sharp
