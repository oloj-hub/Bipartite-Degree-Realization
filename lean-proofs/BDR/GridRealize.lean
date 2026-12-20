import BDR.GridFrame
import BDR.GridCorrections

/-! Turn an integer trade on any ordered tree of visits into an exchange.
The two positive parts guard both ends of the correction panel. -/
open Finset
namespace BDR.Sharp
variable {n H q : ℕ} {G : MarkedGrid n H q}

theorem Frame.realize {lo hi p N h g : ℕ} {w : GridVisit} {B b : ℝ} {e : ℤ}
    (frame : Frame G w lo hi p N) {C : GridSelection}
    (hc : C.Funded (G.pos w.row) (G.up w.row) (G.down w.row) lo hi e b)
    (hB : 1 ≤ B) (hh : h ≤ N) (pay : 4 * B * b ≤ (p : ℝ)*h)
    (hg : (g : ℤ) = (p : ℤ)*h + e) : ∃ A, G.Realizes w A g := by
  obtain ⟨L,R,inL,inR,total,left,right,pre,suf⟩ := frame.choices h hh
  obtain ⟨ml,le,mh⟩ := frame.limits
  obtain ⟨_,upper,lower,ord,bnd⟩ := frame.interior
  have loPos : 0 < lo :=
    (Nat.zero_le (G.mark w.row 0)).trans_lt
      ((G.strict _ _ _ (by omega) lower (by omega)).trans_le ml)
  have dl : Disjoint L.support C.support := by
    apply Finset.disjoint_left.mpr
    intro v vl vc
    have := (inL.2.2 v vl).2
    have := (hc.inside.2.2 v vc).1
    omega
  have dr : Disjoint (L.join C dl).support R.support := by
    rw [GridSelection.join_support]
    apply Finset.disjoint_left.mpr
    intro v vl vr
    have := (inR.2.2 v vr).1
    rcases mem_union.mp vl with h|h
    · have := (inL.2.2 v h).2
      omega
    · have := (hc.inside.2.2 v h).2
      omega
  refine ⟨(L.join C dl).join R dr,?_,?_,?_⟩
  · exact ((inL.weaken le_rfl (by omega)).join (hc.inside.weaken ml mh) dl).join
      (inR.weaken (by omega) le_rfl) dr
  · rw [GridSelection.join_gain,GridSelection.join_gain,hc.gain_eq]
    omega
  · intro s _
    rw [GridSelection.join_profile, GridSelection.join_profile]
    have bn : 0 ≤ b := (abs_nonneg _).trans (hc.prefix_bound s)
    have lp : b ≤ (L.gain (G.pos w.row) : ℝ) := by
      have hl : (p : ℝ)*h ≤ 3 * L.gain (G.pos w.row) := by exact_mod_cast left
      linarith [mul_le_mul_of_nonneg_right hB bn]
    have rp : b ≤ (R.gain (G.pos w.row) : ℝ) := by
      have hr : (p : ℝ)*h ≤ 3 * R.gain (G.pos w.row) := by exact_mod_cast right
      linarith [mul_le_mul_of_nonneg_right hB bn]
    have := pre s
    have := suf s
    have ge := hc.gain_eq
    constructor
    · rcases le_total s lo with low|high
      · rw [C.profile_start _ fun v hv => low.trans (hc.inside.2.2 v hv).1]
        omega
      rw [L.profile_end _ fun v hv => (inL.2.2 v hv).2.trans (by omega)]
      have k : -L.gain (G.pos w.row) ≤ C.profile (G.pos w.row) s := by
        have k := (abs_le.mp ((hc.prefix_bound s).trans lp)).1
        exact_mod_cast k
      omega
    · rcases le_total hi s with high|low
      · rw [C.profile_end _ fun v hv => (hc.inside.2.2 v hv).2.trans high]
        omega
      rw [R.profile_start _ fun v hv => low.trans ((Nat.le_succ _).trans (inR.2.2 v hv).1)]
      have k : -R.gain (G.pos w.row) ≤ C.gain (G.pos w.row) - C.profile (G.pos w.row) s := by
        have k := (abs_le.mp ((hc.suffix_bound s).trans rp)).1
        exact_mod_cast k
      omega

variable {U F : Type*} [Fintype U] [Fintype F] [DecidableEq U]
  {L R : F → U} {p N lo hi : U → ℕ} {B : ℝ} {e : U → ℤ} {b : U → ℝ}

private theorem sum_edges (V : Finset GridVisit) (x y : GridVisit)
    (hx : x ∈ V) (hy : y ∈ V) (m : ℕ) (w : GridVisit) :
    (∑ v ∈ V, ((if w = x ∧ v = y then m else 0) +
      (if v = x ∧ w = y then m else 0))) =
      (if x = w then m else 0) + (if y = w then m else 0) := by
  rw [sum_add_distrib]
  by_cases h : x = w <;> by_cases h' : y = w <;>
    simp_all [eq_comm]

/-- Each edge contributes its nonnegative multiplicity once to each
endpoint. The direction used for the grid depends only on the rows. -/
theorem realize_trade (visit : U → GridVisit)
    (frames : ∀ u, Frame G (visit u) (lo u) (hi u) (p u) (N u))
    (sep : ∀ u v, u ≠ v → (visit u).Separated (visit v))
    (edges : ∀ i, (visit (L i)).Edge (visit (R i)) ∨ (visit (R i)).Edge (visit (L i)))
    (hB : 1 ≤ B) (choices : Available G (fun u => (visit u).row) lo hi e b)
    (tr : GridTrade L R p N B e b) : G.HasExchange := by
  classical
  obtain ⟨z,h,nonneg,positive,ok⟩ := tr
  have inj : Function.Injective visit := by
    intro u v he
    by_contra ne
    have a := sep u v ne
    rw [he] at a
    have := a rfl
    have := (frames v).interior.2.2.2.1
    omega
  have orient (i) : ∃ x y : U, (visit x).Edge (visit y) ∧
      ((x = L i ∧ y = R i) ∨ (x = R i ∧ y = L i)) := by
    rcases edges i with h|h
    · exact ⟨_,_,h,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,_,h,.inr ⟨rfl,rfl⟩⟩
  choose x y face which using orient
  let V := univ.image visit
  have member (u) : visit u ∈ V := mem_image_of_mem visit (mem_univ _)
  let term (i : F) (w v : GridVisit) :=
    if w = visit (x i) ∧ v = visit (y i) then (z i).toNat else 0
  let flow := fun w v => ∑ i, term i w v
  have match_count (u) : (MarkedGrid.incident V flow (visit u) : ℤ) = gridIncident L R z u := by
    unfold MarkedGrid.incident flow
    simp only [← sum_add_distrib]
    rw [sum_comm, Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    unfold term
    rw [sum_edges V _ _ (member _) (member _)]
    rcases which i with ⟨a,b⟩|⟨a,b⟩ <;>
      simp only [a,b,inj.eq_iff, Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Int.toNat_of_nonneg (nonneg i)]
    exact add_comm _ _
  refine G.visit_balance (V := V) (z := flow) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨u,_,rfl⟩ := mem_image.mp hw
    exact (frames u).interior
  · intro w hw v hv hne
    obtain ⟨u,_,rfl⟩ := mem_image.mp hw
    obtain ⟨u',_,rfl⟩ := mem_image.mp hv
    exact sep _ _ (fun he => hne (congrArg visit he))
  · intro w _ v _ pos
    by_contra no
    have zero : flow w v = 0 := by
      apply sum_eq_zero
      intro i _
      unfold term
      split
      · next eq => exact (no (by rw [eq.1,eq.2]; exact face i)).elim
      · rfl
    omega
  · obtain ⟨i,hi⟩ : ∃ i, 0 < z i := by
      by_contra! no
      exact positive.not_ge (sum_nonpos fun i _ => no i)
    refine ⟨_,member (x i),_,member (y i),?_⟩
    apply lt_of_lt_of_le _ (single_le_sum (f := fun j => term j (visit (x i)) (visit (y i)))
      (fun _ _ => Nat.zero_le _) (mem_univ i))
    simp [term,hi]
  · intro w hw
    obtain ⟨u,_,rfl⟩ := mem_image.mp hw
    obtain ⟨C,hC⟩ := choices u
    exact (frames u).realize hC hB (ok u).1 (ok u).2.2 ((match_count u).trans (ok u).2.1)

end BDR.Sharp
