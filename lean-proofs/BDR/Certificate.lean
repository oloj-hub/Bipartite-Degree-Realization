import BDR.Structure
import BDR.Lift
import BDR.Stretch

/-!
# Small witnesses for realizable sequences

Contract copies of the same grade, restore omitted grades, and put the
separating grade into all bags. This gives a decomposition for the turns.
Each chosen cutoff is used on a whole interval of ranks. One turn on
that interval suffices to extend the decomposition to every comparison.
-/

namespace BDR

open Layout Exchange

variable {n k : ℕ} {d : Fin n → ℕ} {s : Finset (Fin n)} {M : ℤ}

theorem HasPathwidthAtMost.weaken {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (hw : HasPathwidthAtMost G k) (h : k ≤ l) : HasPathwidthAtMost G l := by
  obtain ⟨m,bags,dec,bound⟩ := hw
  exact ⟨m,bags,dec,fun i => le_trans (bound i) (Nat.succ_le_succ h)⟩

private theorem fit_width (n : ℕ) : 90 * H n * (tracks n + 2) + 4 ≤ width n := by
  have h : 2 ≤ H n := by unfold H; omega
  have hn : 2 ≤ H n * (tracks n + 2) := h.trans (Nat.le_mul_of_pos_right _ (by omega))
  unfold width
  rw [Nat.mul_assoc, Nat.mul_assoc]
  omega

theorem contact_width (hn : 2 ≤ n) (hd : ∀ v, d v < n)
    (hm : Maximizing n M (s.val.map d) (sᶜ.val.map d)) :
    ∃ G : SimpleGraph (Grade n), HasPathwidthAtMost G (width n) ∧
      (∀ i j : Grade n, i.val + 1 = j.val → G.Adj i j) ∧
      ∀ i j : Grade n, GreedyContact n (rankSlack d s) i.val j.val → G.Adj j i ∨ j = i := by
  classical
  obtain ⟨t,hsep⟩ := GreedyContact.separator n (rankSlack d s)
  let E := Turn n (rankSlack d s) t
  have hs (e : E) : Turn.low e ≤ t ∧ t ≤ Turn.high e := hsep _ _ e.property.1
  obtain ⟨x,y,ord,coords⟩ := Turn.ordered (T := rankSlack d s) (t := t)
  obtain ⟨r,hw⟩ := expanded_width ord coords (Turn.no_tracks hn hd hm hs)
  have mx (a b : E) (h : x a < x b) : Turn.high b ≤ Turn.high a := by
    have he := coords.monoX a b h
    unfold Turn.X at he
    apply Fin.le_def.mpr
    have ha := (Turn.high a).isLt
    have hb := (Turn.high b).isLt
    omega
  have my (a b : E) (h : y a < y b) : Turn.low a ≤ Turn.low b :=
    Fin.le_def.mpr (coords.monoY a b h)
  obtain ⟨G,hG,pub,keep⟩ := lift_width hw ord mx my hs Turn.ends
  refine ⟨G,hG.weaken (fit_width n),pub,?_⟩
  intro i j hc
  rcases (hsep i j hc).1.eq_or_lt with he | hlt
  · apply keep
    rcases min_choice i j with h | h
    · exact Or.inr (Or.inl (h.symm.trans he))
    · exact Or.inl (h.symm.trans he)
  · let e : E := ⟨(i,j),hc,Or.inl hlt⟩
    rcases le_total i j with h | h
    · exact keep j i (Or.inr (Or.inr ⟨e, (max_eq_right h).symm, (min_eq_left h).symm⟩))
    · exact (keep i j (Or.inr (Or.inr ⟨e, (max_eq_left h).symm, (min_eq_right h).symm⟩))).imp
        SimpleGraph.Adj.symm Eq.symm

/-- The graph of rank comparisons for a maximizing split has small pathwidth. -/
theorem bounded_certificate (hn : 2 ≤ n) (h : Realizable d) :
    ∃ s c, Ranks d s c ∧ HasPathwidthAtMost (comparisons c) (2 * (width n + 1) - 1) := by
  obtain ⟨s,hm⟩ := exists_maximizing_split h
  obtain ⟨hs,rows⟩ := hm.toRows
  obtain ⟨c,hc,anti,anchor⟩ := anchored_ranks_of_rows h.degree_lt hs rows
  obtain ⟨G,hw,pub,edge⟩ := contact_width hn h.degree_lt hm
  refine ⟨s,c,hc,hw.stretch c pub ?_ ?_ ?_⟩
  · intro u v huv
    rw [comparisons, SimpleGraph.fromRel_adj] at huv
    have forward (i j : Grade n) (hi : i.val+1 = j.val) := pub i j hi
    rcases huv.2 with (he|he|he|he)|(he|he|he|he)
    · exact .inl he
    · exact .inr (.inl (forward _ _ he))
    · exact .inr (.inl (forward _ _ he).symm)
    · exact .inr (.inr (.inl he))
    · exact .inl he.symm
    · exact .inr (.inl (forward _ _ he).symm)
    · exact .inr (.inl (forward _ _ he))
    · exact .inr (.inr (.inr he))
  · intro i j l hij hjl he
    exact le_antisymm (he.le.trans (anti hjl)) (anti hij)
  · intro i
    obtain ⟨j,_,hj,ht⟩ := anchor i
    refine ⟨j,hj,?_⟩
    rw [← hj]
    exact edge _ _ ht

end BDR
