import BDR.GridFrame
import BDR.GridDescent
import BDR.GridGroups

/-!
# Building equal primary gains in a superblock

Pair the two lists across the panel, and group the paired gains by
their total. The same selected indices are used on both sides. Each
side earns at least a third of the total since the two individual
gains of each pair are in the same dyadic bin.
-/

namespace BDR.Sharp
open Finset

variable {n H q T a i m U M : ℕ} {G : MarkedGrid n H q}

namespace Groups

private theorem grouping_size (hn : Nat.log 2 n + 1 ≤ T^3) :
    4*(T^3+2)*(2*n) + 1 < 2^(4*(T^3+2)) := by
  have scale : 4*(T^3+2) ≤ 2^(T^3+4) := by
    rw [show T^3+4 = (T^3+2)+2 by omega, Nat.pow_add, Nat.mul_comm 4]
    exact Nat.mul_le_mul_right 4 Nat.lt_two_pow_self.le
  have nle : 2*n ≤ 2^(T^3+1) := by
    rw [Nat.pow_succ, Nat.mul_comm 2 n]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_of_log_lt (by decide) hn).le
  have prod := Nat.mul_le_mul scale nle
  rw [← Nat.pow_add] at prod
  have high : 2^((T^3+4 + (T^3+1))+2) ≤ 2^(4*(T^3+2)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add _ _ 2] at high
  have := Nat.pow_pos (n := T^3+4 + (T^3+1)) (by decide : 0 < 2)
  omega

private theorem grouping_loss (ht : 4096 ≤ T) :
    4 * (4*(T^3+2))^2 ≤ 2^(T/10) := by
  have aux (k : ℕ) (hk : 12 ≤ k) : 10*(8 + (k+1)*6) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [Nat.pow_succ]; omega
  let k := Nat.log 2 T
  have hk : 12 ≤ k := Nat.le_log_of_pow_le (by decide) ht
  have bound : 8+(k+1)*6 ≤ T/10 := by
    have := (aux k hk).trans (Nat.pow_log_le_self _ (by omega))
    omega
  have sq : 2 ≤ T^3 := (show 2 ≤ T by omega).trans (Nat.le_pow (by decide))
  have small : 4*(T^3+2) ≤ 8*T^3 := by omega
  have t : T ≤ 2^(k+1) := (Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _)).le
  calc
    _ ≤ 4 * (8*T^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)
    _ = 2^8 * T^6 := by ring
    _ ≤ 2^8 * (2^(k+1))^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t _)
    _ = 2^(8+(k+1)*6) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) bound

/-- Integer form of the two inequalities (22). The set A is a union
of h disjoint groups of total p each. -/
theorem primary_totals (ht : 4096 ≤ T) (hn : Nat.log 2 n + 1 ≤ T^3)
    (hm : 2^T ≤ M) (d : Fin M → ℕ)
    (bounds : ∀ j, U ≤ d j ∧ d j ≤ 2*U ∧ d j ≤ 2*n) :
    ∃ p N : ℕ, U ≤ p ∧ p ≤ 2^(T/10)*U ∧ M ≤ 2^(T/10)*N ∧
      ∀ h ≤ N, ∃ A : Finset (Fin M), ∑ j ∈ A, d j = p*h := by
  let k := 4*(T^3+2)
  let F := 2^(T/10)
  let K := M / F
  have pos : 0 < k := by unfold k; omega
  have fp : 0 < F := Nat.pow_pos (by decide)
  have kp : 1 ≤ K := (Nat.le_div_iff_mul_le fp).mpr (by
    rw [Nat.one_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans hm)
  have loss : 4*k^2 ≤ F := grouping_loss ht
  have small : k ≤ K*k^2 := (Nat.le_pow (by decide)).trans (Nat.le_mul_of_pos_left _ kp)
  have many : 2*K*k*k + k ≤ (univ : Finset (Fin M)).card := by
    rw [card_univ,Fintype.card_fin]
    calc
      _ = 2 * (K*k^2) + k := by ring
      _ ≤ 4 * (K*k^2) := by omega
      _ = K*(4*k^2) := by ring
      _ ≤ K*F := Nat.mul_le_mul_left _ loss
      _ ≤ _ := Nat.div_mul_le_self _ _
  obtain ⟨j,hj,le,p,C,sub,disj,count⟩ :=
    pack univ d pos (fun t _ => (bounds t).2.2) (grouping_size hn) many
  obtain ⟨A,hA⟩ := card_pos.mp (kp.trans count.le)
  obtain ⟨⟨_,card⟩,val⟩ := (mem_fiber univ d).mp (sub hA)
  have lower : U ≤ p := by
    obtain ⟨u,hu⟩ := card_pos.mp (card.symm ▸ hj : 0 < A.card)
    rw [← val]
    exact (bounds u).1.trans (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hu)
  have upper : p ≤ F*U := by
    have total := sum_le_card_nsmul A d (2*U) (fun t _ => (bounds t).2.1)
    rw [val, card, Nat.nsmul_eq_mul, ← Nat.mul_assoc] at total
    have sq : k ≤ k^2 := Nat.le_pow (by decide)
    exact total.trans (Nat.mul_le_mul_right U (by omega))
  have supply : M ≤ F*C.card := by
    have many' := (Nat.div_lt_iff_lt_mul fp).mp count
    rw [Nat.mul_comm]
    exact many'.le
  refine ⟨p,C.card,lower,upper,supply,fun h hh => ?_⟩
  obtain ⟨B,hs,sz⟩ := exists_subset_card_eq hh
  refine ⟨B.biUnion id, ?_⟩
  have dB : (B : Set (Finset (Fin M))).PairwiseDisjoint id :=
    disj.subset (show B ⊆ C from hs)
  rw [sum_biUnion dB]
  have each (s) (h : s ∈ B) : ∑ i ∈ id s, d i = p :=
    ((mem_fiber univ d).mp (sub (hs h))).2
  rw [sum_congr rfl each, sum_const, sz, Nat.nsmul_eq_mul, Nat.mul_comm]

end Groups

namespace MarkedGrid.Primary

theorem side_choices {l r lo hi : ℕ} (h : G.Primary i l r U M)
    (row : i < H) (hl : lo ≤ G.mark i l) (hr : G.mark i r ≤ hi) :
    ∃ f : Fin M → ℕ, (∀ j, U < 2*f j ∧ f j ≤ U ∧ f j ≤ n) ∧
      ∀ A : Finset (Fin M), ∃ p : GridSelection,
        p.Inside (G.pos i) (G.up i) (G.down i) lo hi ∧
        p.gain (G.pos i) = (∑ j ∈ A, f j : ℕ) ∧
        ∀ s, 0 ≤ p.profile (G.pos i) s ∧ p.profile (G.pos i) s ≤ p.gain (G.pos i) := by
  obtain ⟨x,y,ok⟩ := h
  simp only [ite_true] at ok
  let f (j) := G.pos i (y j) - G.pos i (x j)
  refine ⟨f, fun j => ?_, fun A => ?_⟩
  · have := ok j
    have := G.pos_le i (y j) row (mem_union_right _ (ok j).2.1)
    unfold f
    omega
  have mem (j : Fin M) (_ : j ∈ A) : x j ∈ G.up i ∧ y j ∈ G.down i ∧
      lo ≤ G.pos i (x j) ∧ G.pos i (x j) < G.pos i (y j) ∧ G.pos i (y j) ≤ hi := by
    obtain ⟨hx,hy,l,r,g⟩ := ok j
    exact ⟨hx,hy,hl.trans l,by omega,r.trans hr⟩
  obtain ⟨p,inside,gain,prof⟩ :=
    GridSelection.forward _ _ _ x y A x.injective y.injective mem rfl
  exact ⟨p,inside,gain,fun s => by rw [gain]; exact prof s⟩

end MarkedGrid.Primary

theorem frame_of_primary {w : GridVisit} {lo hi l r x y : ℕ}
    (ht : 4096 ≤ T) (hn : Nat.log 2 n + 1 ≤ T^3) (hm : 2^T ≤ M)
    (hw : w.Interior H q)
    (limits : G.mark w.row w.left ≤ lo ∧ lo ≤ hi ∧ hi ≤ G.mark w.row w.right)
    (ll : G.mark w.row w.left ≤ G.mark w.row l) (lr : G.mark w.row r < lo)
    (rl : hi < G.mark w.row x) (rr : G.mark w.row y ≤ G.mark w.row w.right)
    (L : G.Primary w.row l r U M) (R : G.Primary w.row x y U M) :
    ∃ p N, U ≤ p ∧ p ≤ 2^(T/10)*U ∧ M ≤ 2^(T/10)*N ∧ Frame G w lo hi p N := by
  have row : w.row < H := lt_trans (Nat.lt_succ_self _) hw.2.1
  obtain ⟨f,hf,left⟩ := L.side_choices row ll (by omega : G.mark w.row r ≤ lo-1)
  obtain ⟨g,hg,right⟩ := R.side_choices row (show hi+1 ≤ G.mark w.row x from rl) rr
  let d (j) := f j + g j
  have bounds (j) : U ≤ d j ∧ d j ≤ 2*U ∧ d j ≤ 2*n := by
    have := hf j
    have := hg j
    unfold d
    omega
  obtain ⟨p,N,lower,upper,count,choose⟩ := Groups.primary_totals ht hn hm d bounds
  refine ⟨p,N,lower,upper,count,hw,limits,fun h hh => ?_⟩
  obtain ⟨A,ha⟩ := choose h hh
  obtain ⟨P,inP,pP,bP⟩ := left A
  obtain ⟨Q,inQ,pQ,bQ⟩ := right A
  have one (j) : d j ≤ 3*f j ∧ d j ≤ 3*g j := by
    have := hf j
    have := hg j
    unfold d
    omega
  have sideP := sum_le_sum (s := A) (fun j _ => (one j).1)
  have sideQ := sum_le_sum (s := A) (fun j _ => (one j).2)
  rw [ha, ← mul_sum] at sideP sideQ
  unfold d at ha
  rw [sum_add_distrib] at ha
  refine ⟨P,Q,inP,inQ,?_,?_,?_,bP,bQ⟩
  · rw [pP,pQ]
    exact_mod_cast ha
  · rw [pP]
    exact_mod_cast sideP
  · rw [pQ]
    exact_mod_cast sideQ

/-- One visit occupies the entire superblock. Layer i is grid row i+1. -/
def superVisit (T a i : ℕ) : GridVisit :=
  ⟨i+1, (initialInterval T a 0 0).left,
    (initialInterval T a (2^(5*T)-1) (2^(8*T)-1)).right⟩

theorem superVisit_before {a' i' : ℕ} (T : ℕ) (order : a < a') :
    (superVisit T a i).right + 10 < (superVisit T a' i').left :=
  initialInterval_sep (by have h : 0 < 2^(5*T) := Nat.pow_pos (by decide); omega)
    (by have h : 0 < 2^(8*T) := Nat.pow_pos (by decide); omega) (Or.inl order)

theorem superVisit_edge {a' : ℕ} (T i : ℕ) (order : a' < a) :
    (superVisit T a i).Edge (superVisit T a' (i+1)) := by
  have := superVisit_before (i := i+1) (i' := i) T order
  exact ⟨rfl,by omega⟩

theorem superVisit_separated {a' : ℕ} (T i i' : ℕ) (distinct : a ≠ a') :
    (superVisit T a i).Separated (superVisit T a' i') := by
  intro _
  rcases lt_or_gt_of_ne distinct with lt|gt
  · have := superVisit_before (i := i) (i' := i') T lt
    exact Or.inl (by omega)
  · have := superVisit_before (i := i') (i' := i) T gt
    exact Or.inr (by omega)

theorem initialInterval_inside {b c : ℕ} (i : ℕ) (hb : b < 2^(5*T)) (hc : c < 2^(8*T)) :
    (superVisit T a i).left ≤ (initialInterval T a b c).left ∧
    (initialInterval T a b c).left ≤ (initialInterval T a b c).right ∧
    (initialInterval T a b c).right ≤ (superVisit T a i).right := by
  have index : intervalIndex T a 0 0 ≤ intervalIndex T a b c ∧
      intervalIndex T a b c ≤ intervalIndex T a (2^(5*T)-1) (2^(8*T)-1) := by
    unfold intervalIndex
    exact ⟨Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.zero_le b) _))
      (Nat.zero_le c), Nat.add_le_add (Nat.mul_le_mul_right _
        (Nat.add_le_add_left (by omega) _)) (by omega)⟩
  simp only [superVisit, initialInterval]
  have left := Nat.mul_le_mul_right (levelGaps T (12*T)+11) index.1
  have right := Nat.mul_le_mul_right (levelGaps T (12*T)+11) index.2
  omega

theorem superVisit_interior (ht : 1 ≤ T) (hh : T^5+2 ≤ H) (hq : 2^(3000*T) ≤ q)
    (ha : a < 2^(10*T)) (hi : i < T^5) : (superVisit T a i).Interior H q := by
  have hp : 0 < 2^(5*T) := Nat.pow_pos (by decide)
  have hc : 0 < 2^(8*T) := Nat.pow_pos (by decide)
  have left : 10 ≤ (superVisit T a i).left := (initialInterval_bounds ht ha hp hc).1
  have right : (superVisit T a i).right + 10 < q :=
    (initialInterval_bounds ht ha (by omega : 2^(5*T)-1 < 2^(5*T))
      (by omega : 2^(8*T)-1 < 2^(8*T))).2.trans_le hq
  have inside := initialInterval_inside (a := a) i hp hc
  exact ⟨Nat.succ_pos _,by change i+2 < H; omega,by omega,by omega,by omega⟩

namespace Representative

variable (R : Representative G T a)

def panelLo (i : ℕ) := G.mark (i+1) (initialInterval T a R.b 0).left

def panelHi (i : ℕ) := G.mark (i+1) (initialInterval T a R.b (2^(8*T)-1)).right

theorem in_panel (ht : 1 ≤ T) (hq : 2^(3000*T) ≤ q) (hi : i+1 < H)
    {k : ℕ} (hk : k < 2^(8*T)) :
    R.panelLo i ≤ G.mark (i+1) (initialInterval T a R.b k).left ∧
    G.mark (i+1) (initialInterval T a R.b k).right ≤ R.panelHi i := by
  have low := initialInterval_bounds ht R.ha R.hb hk
  have high := initialInterval_bounds ht R.ha R.hb (by omega : 2^(8*T)-1 < 2^(8*T))
  have h₁ : (initialInterval T a R.b 0).left ≤ (initialInterval T a R.b k).left := by
    simp only [initialInterval, intervalIndex]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.zero_le k) _)) _
  have h₂ : (initialInterval T a R.b k).right ≤
      (initialInterval T a R.b (2^(8*T)-1)).right := by
    simp only [initialInterval, intervalIndex]
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (by omega) _)) _) _
  have := initialInterval_inside (a := a) i R.hb hk
  exact ⟨G.mark_mono hi h₁ (by omega), G.mark_mono hi h₂ (by omega)⟩

theorem panel_limits (ht : 1 ≤ T) (hq : 2^(3000*T) ≤ q) (hi : i+1 < H)
    (hw : (superVisit T a i).right < q) :
    G.mark (i+1) (superVisit T a i).left ≤ R.panelLo i ∧
    R.panelLo i ≤ R.panelHi i ∧ R.panelHi i ≤ G.mark (i+1) (superVisit T a i).right := by
  have hc : 0 < 2^(8*T) := Nat.pow_pos (by decide)
  obtain ⟨l,m,r⟩ := initialInterval_inside (a := a) i R.hb hc
  have up := (initialInterval_inside (a := a) i R.hb (by omega : 2^(8*T)-1 < 2^(8*T))).2.2
  have lt := r.trans_lt hw
  exact ⟨G.mark_mono hi l (m.trans_lt lt),
    (G.mark_mono hi m lt).trans (R.in_panel ht hq hi hc).2,
    G.mark_mono hi up hw⟩

/-- Pair one copy before the panel with one copy after it. Grouping
gives (22) and both profile bounds at all multiplicities up to N. -/
theorem frame (ht : 4096 ≤ T) (hn : Nat.log 2 n + 1 ≤ T^3)
    (hh : T^5+2 ≤ H) (hq : 2^(3000*T) ≤ q) (hi : i < T^5)
    (hu : U ≤ T^3+1) (hm : T ≤ m) (hm' : m ≤ T^3+1)
    (p : G.Primary (i+1) (R.panelInterval R.b).left (R.panelInterval R.b).right (2^U) (2^m)) :
    ∃ p N, 2^U ≤ p ∧ p ≤ 2^(T/10) * 2^U ∧ 2^m ≤ 2^(T/10) * N ∧
      Frame G (superVisit T a i) (R.panelLo i) (R.panelHi i) p N := by
  obtain ⟨L,D,l,d,early,late,offer⟩ := R.primary i U m hi hu hm' p
  have pos : 0 < 2^(2*T) := Nat.pow_pos (by decide)
  obtain ⟨j,hj⟩ := card_pos.mp (pos.trans_le l)
  obtain ⟨k,hk⟩ := card_pos.mp (pos.trans_le d)
  have jlt := early _ hj
  obtain ⟨kgt,ku⟩ := late _ hk
  have ju := jlt.trans R.hb
  have left := offer j (mem_union_left _ hj)
  have right := offer k (mem_union_right _ hk)
  have row : i+1 < H := by omega
  have ht' : 1 ≤ T := by omega
  have hw := superVisit_interior ht' hh hq R.ha hi
  have bound : (superVisit T a i).right < q := by have := hw.2.2.2.2; omega
  have lim := R.panel_limits ht' hq row bound
  obtain ⟨ll,mm,rr⟩ := initialInterval_inside (a := a) i ju (R.hc j ju)
  obtain ⟨l',m',r'⟩ := initialInterval_inside (a := a) i ku (R.hc k ku)
  have zero : 0 < 2^(8*T) := Nat.pow_pos (by decide)
  have lo := initialInterval_inside (a := a) i R.hb zero
  have before := initialInterval_sep (a := a) (a' := a) (c' := 0) ju (R.hc j ju)
    (Or.inr ⟨rfl,Or.inl jlt⟩)
  have after := initialInterval_sep (a := a) (a' := a) (c' := R.c k) R.hb
    (by omega : 2^(8*T)-1 < 2^(8*T)) (Or.inr ⟨rfl,Or.inl kgt⟩)
  exact frame_of_primary ht hn (Nat.pow_le_pow_right (by decide) hm) hw lim
    (G.mark_mono row ll (mm.trans_lt (rr.trans_lt bound)))
    (G.strict _ _ _ row ((Nat.le_add_right _ 10).trans_lt before) (by omega))
    (G.strict _ _ _ row ((Nat.le_add_right _ 10).trans_lt after) (m'.trans_lt (r'.trans_lt bound)))
    (G.mark_mono row r' bound) left right

end Representative
end BDR.Sharp
