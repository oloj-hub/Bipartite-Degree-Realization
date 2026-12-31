import BDR.Lower.NewEnd

/-!
# The two new ends at a split

Removing the middle group leaves a left and a right half. Apply
the horizontal estimate to the middle group first. In every
nontrivial half this supplies the missing hypothesis of new_end.
-/
namespace BDR.Lower.Plan
variable {p : Plan} {a b : Layout} {i j k t : ℕ}

theorem short_halves (h : Aligned p.d i j (t+1)) (m : i+2^t = k) (b : j ≤ p.f) :
    p.Short k i k ∧ p.Short k k j := by
  obtain ⟨l,r,e⟩ := h.halves m
  have u := r.length
  have := pow_pos (by decide : (0:ℕ) < 2) t
  exact ⟨⟨by omega,by omega,by omega,by omega,fun _ x y => e.symm ▸ l.inner x y⟩,
    ⟨by omega,by omega,by omega,b,fun _ x y => e.symm ▸ r.inner x y⟩⟩

theorem ranked_halves (h : Aligned p.d i j (t+1)) (m : i+2^t = k) (b : j ≤ p.f)
    (u : 0 < t) : p.Ranked ⟨i,k-1,false⟩ ∧ p.Ranked ⟨k,j-1,true⟩ := by
  obtain ⟨l,r,_⟩ := h.halves m
  have v := r.length
  have := one_lt_pow₀ (by decide : (1:ℕ) < 2) u.ne'
  obtain ⟨a,d,e,z⟩ := h.ends m u
  constructor
  · refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [Wing.old,Wing.fresh,Bool.false_eq_true,if_false]
    · omega
    · omega
    · omega
    · exact d.trans_lt a
    · intro s hs q
      rw [d]
      exact l.interior hs (by omega)
  · refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [Wing.old,Wing.fresh,if_true]
    · omega
    · omega
    · omega
    · exact e.trans_lt z
    · intro s hs q
      rw [e]
      exact r.interior hs (by omega)

namespace Validated
variable (h : p.Validated a b p.g)
include h

theorem central (e : Aligned p.d i j (t+1)) (m : i+2^t = k) (v : j ≤ p.f)
    (u : Close (a.turn i) (p.A₀.turn i) (10*p.W))
    (w : Close (a.before j) (p.A₀.before j) (10*p.W)) :
    |dx (a.before k) (p.A₀.before k)| ≤ 2*p.W := by
  obtain ⟨l,r⟩ := short_halves e m v
  exact h.middle l.pos l.mid (l.from_left h.includedA u.row) (r.from_right h.includedA w.row)

theorem propagate (e : Aligned p.d i j (t+1)) (m : i+2^t = k) (v : j ≤ p.f)
    (t₀ : 0 < t)
    (u : Close (a.turn i) (p.A₀.turn i) (10*p.W))
    (w : Close (a.before j) (p.A₀.before j) (10*p.W)) :
    Close (a.before k) (p.A₀.before k) (10*p.W) ∧
      Close (a.turn k) (p.A₀.turn k) (10*p.W) := by
  have x := h.central e m v u w
  have s := (short_halves e m v).1.pos
  have g := (short_halves e m v).2.order
  obtain ⟨l,r⟩ := ranked_halves e m v t₀
  have y : |dx (a.turn k) (p.A₀.turn k)| ≤ 2*p.W := x
  have a₁ := h.new_end l
  have b₁ := h.new_end r
  simp only [Wing.start,Wing.stop,Bool.false_eq_true,if_false,if_true,
    Nat.sub_add_cancel (show 1 ≤ k by omega),Nat.sub_add_cancel (show 1 ≤ j by omega)] at a₁ b₁
  exact ⟨a₁ u x,b₁ w y⟩

theorem one_group (v : i < p.f) :
    |dy (a.before (i+1)) (p.A₀.before (i+1)) - dy (a.turn i) (p.A₀.turn i)| ≤ 2*p.g := by
  have e := y_shift (a.before (i+1)) (p.A₀.before (i+1))
  rw [Groups.y_next,Groups.y_next,y_shift (a.turn i) (p.A₀.turn i)] at e
  have := h.includedA.probes v
  have := p.referenceA.probes v
  have := num_nn (a.P i)
  have := num_nn (p.A₀.P i)
  rw [abs_le]
  omega

end Validated
end BDR.Lower.Plan
