import BDR.Lower.Enlarge
import BDR.Lower.Graph

/-!
# From two pinned matrices to a single graphical degree sequence

The forward direction preserves all margins. In the reverse direction
the totals are exact and every rectangular cut has deficit at most g.
Only this weaker conclusion is used in the rest of the proof.
-/
namespace BDR.Lower.Boards
open Multiset
variable {w : Boards}

theorem forward (h : w.Valid) (H : w.accepts Gale) : dividesBDR w.output := by
  obtain ⟨r,c,s,d,er,ec,ara,aca,arb,acb,g,f⟩ := H
  let x : Batch := ⟨w.p.row.a,0,r⟩
  let y : Batch := ⟨w.p.col.a,0,c⟩
  let x' : Batch := ⟨0,w.p.row.b,s⟩
  let y' : Batch := ⟨0,w.p.col.b,d⟩
  have sx : w.p.row.Split x x' := ⟨add_zero _,zero_add _,er⟩
  have sy : w.p.col.Split y y' := ⟨add_zero _,zero_add _,ec⟩
  have e₁ : x.all = w.p.row.a+r := by simp [Batch.all, x]
  have e₂ : y.all = w.p.col.a+c := by simp [Batch.all, y]
  have e₃ : x'.all = w.p.row.b+s := by simp [Batch.all, x']
  have e₄ : y'.all = w.p.col.b+d := by simp [Batch.all, y']
  rw [← e₁] at ara g
  rw [← e₂] at aca g
  rw [← e₃] at arb f
  rw [← e₄] at acb f
  obtain ⟨ha,hb,hc,hd⟩ := h.tips
  have R (u v : Batch) (p : w.p.row.Split u v) :
      ∀ z ∈ u.code w.T w.p.key 1, 1 ≤ z := fun z hz =>
    (h.rbound z (subset_of_le ((le_add_right _ _).trans_eq (p.join _ _ _)) hz)).1
  have S (u v : Batch) (p : w.p.col.Split u v) :
      ∀ z ∈ u.code w.T w.p.key (-1), 1 ≤ z := fun z hz =>
    (h.cbound z (subset_of_le ((le_add_right _ _).trans_eq (p.join _ _ _)) hz)).1
  have q := Tip.realize ha hc w.p.key_pos ara aca (R _ _ sx) (S _ _ sy) (by
    simp [x,y,A,C,Pool.red,Batch.fee]) g
  have q' := Tip.realize hb hd w.p.key_pos arb acb (R _ _ sx.flip) (S _ _ sy.flip) (by
    simp only [x',y',B,D,Pool.charge,Pool.blue,Batch.fee,num_zero]
    have : w.p.key = w.p.red+1 := rfl
    linarith) f
  have := h.room
  unfold output U V
  rw [axis_join ha (by omega) sx, axis_join hc (by omega) sy]
  exact squares_to_bdr (Tip.num_line _ ha (ara.trans_le hc.small.le))
    (Tip.num_line _ hb (arb.trans_le hd.small.le)) (Tip.num_line _ hc (aca.trans_le ha.small.le))
    (Tip.num_line _ hd (acb.trans_le hb.small.le)) q q'

private theorem pin_test {x y x' y' : Batch} {b : Tip}
    (h : w.Valid) (hb : b.Good w.Q w.T) (bd : b.fee = 0 ∨ b.fee = w.p.key)
    (sx : w.p.row.Split x x') (sy : w.p.col.Split y y')
    (hx : num x.all = b.target) (hy : num y.all = w.A.target)
    (G : Gale (w.A.line w.Q w.T w.p.key 1 x) (b.line w.Q w.T w.p.key (-1) y)) :
    x.all.sum = y.all.sum ∧ b.fee = 0 ∧ x.fee w.p.key + y.fee w.p.key = w.p.red := by
  have eq := Tip.remove_balance h.tips.1 hb hx hy G
  have div₁ := mass_dvd (s := x.all) (fun z hz => (h.row z (subset_of_le sx.sub hz)).2)
  have div₂ := mass_dvd (s := y.all) (fun z hz => (h.col z (subset_of_le sy.sub hz)).2)
  have hk := w.p.key_pos
  have hv : 0 ≤ w.p.key := by omega
  have := sx.fee_le hv
  have := sy.fee_le hv
  have := w.p.total
  have := w.p.red_le
  have := h.pins
  have := w.p.red_nn
  have := Batch.fee_nn hv x
  have := Batch.fee_nn hv y
  have k : w.p.key = w.p.red+1 := rfl
  have l : w.A.fee = w.p.red := rfl
  obtain ⟨h₁,h₂⟩ := sep div₁ div₂ eq (by omega) (by omega)
  omega

theorem backward (h : w.Valid) (H : dividesBDR w.output) : w.accepts (slack w.g) := by
  obtain ⟨nr,nl,ne,_⟩ := h.info
  have rect := bdr_to_rectangles nr nl ne H
  obtain ⟨ha,hb,hc,hd⟩ := h.tips
  have ht := h.sizes.1
  have hr := h.room
  have sr : num w.p.row.all ≤ w.T := by omega
  have sl : num w.p.col.all ≤ w.T := by omega
  have pairs := squares (M := w.M) rfl rfl (by omega) ha hb hc hd rfl rfl rfl rfl
    hr.1 hr.2 h.rbound h.cbound rect
  have right : TwoLines w.Q w.T w.p.key w.A w.B w.C w.D w.p.row w.p.col := by
    rcases pairs with done | ⟨x,y,x',y',sx,sy,G,G'⟩
    · exact done
    obtain ⟨nx,ny,_⟩ := force_dims ha hb hd hc (h.rows.trans (add_comm _ _)) h.cols sr sl sx sy G G'
    have z := (pin_test h hd (.inr rfl) sx sy nx ny G).2.1
    exact False.elim ((show w.p.key ≠ 0 by have := w.p.key_pos; omega) z)
  obtain ⟨x,y,x',y',sx,sy,G,G'⟩ := right
  obtain ⟨nx,ny,nx',ny'⟩ := force_dims ha hb hc hd h.rows h.cols sr sl sx sy G G'
  obtain ⟨bal,_,fee⟩ := pin_test h hc (.inl rfl) sx sy nx ny G
  obtain ⟨ea,eb,za,zb,zc,zd,ec,ed⟩ := Pool.recover sx sy fee
  have other := h.bal
  rw [← sx.all_add, ← sy.all_add, sum_add, sum_add, bal] at other
  have hk : 0 ≤ w.p.key := by have := w.p.key_pos; omega
  have c := Tip.remove ha hc hk ny G
  have d := Tip.remove hb hd hk ny' G'
  have big : w.A.fee ≤ w.g ∧ w.B.fee ≤ w.g := by
    have := w.p.red_le
    have := h.pins
    change w.p.red ≤ w.g ∧ w.p.charge + 1 ≤ w.g
    omega
  have u : slack w.g x.all y.all :=
    ⟨bal,fun i hi j hj => (c i hi j hj).trans (add_le_add_right big.1 _)⟩
  have v : slack w.g x'.all y'.all :=
    ⟨add_left_cancel other,fun i hi j hj => (d i hi j hj).trans (add_le_add_right big.2 _)⟩
  refine ⟨x.f,y.f,x'.f,y'.f,sx.f,sy.f,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Batch.all,ea,eb,ec,ed,za,zb,zc,zd,zero_add,add_zero] at nx ny nx' ny' u v
  · exact nx
  · exact ny
  · exact nx'
  · exact ny'
  · exact u
  · exact v

theorem output_graphical {n : ℕ} {d : Fin n → ℕ} (h : w.Valid) (e : entries d Finset.univ = w.output) :
    graphical d := by
  obtain ⟨a,b,c,r,s,t⟩ := h.info
  exact graphical_degrees a b c r s t e

end BDR.Lower.Boards
