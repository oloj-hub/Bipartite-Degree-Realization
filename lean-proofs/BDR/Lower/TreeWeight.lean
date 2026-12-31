import BDR.Lower.Weights

/-! # Summing the weights over the tree -/
namespace BDR.Lower.Tree
variable (T : Tree)

def cost (s : ℕ) := (2*(2:ℤ)^s-1)*T.perNode

@[simp] theorem cost_zero : T.cost 0 = T.perNode := by unfold cost; ring

theorem cost_step (s : ℕ) :
    T.cost (s+1) = T.cost s + T.perNode + T.cost s := by
  unfold cost
  rw [pow_succ]
  ring

theorem branch {i : ℕ} (hi : i ≤ T.w.last) {u b : ℤ} (hu : |u| = 1)
    {s : ℕ} (hs : s+1 ≤ T.d) (hb : |b| ≤ T.q (T.d-(s+1))) {x : Bag}
    (h : ∀ j, |j| ≤ T.q (T.d-s) → T.Weighted u (T.origin i s) j x (T.cost s))
    {a v : ℤ} (hv : v = T.Λ ∨ v = -T.Λ)
    (e : a + T.origin i s - T.origin i (s+1) = T.H*(T.bias i+v)*T.q (s+1)) :
    T.Weighted u (T.origin i (s+1)) b (shift a x) (T.cost s) := by
  apply (h _ (T.weight_change hu hs hb (T.route_bound hi hv))).move
  rw [e]
  convert dvd_mul_of_dvd_left (mul_dvd_mul_left T.H (T.reverse hs)) (u*(T.bias i+v)) using 1
  · rfl
  · ring

theorem weight_deck {i : ℕ} (hi : i ≤ T.w.last) {u : ℤ} (hu : |u| = 1)
    {s : ℕ} (hs : s ≤ T.d) (t : ℕ) (b : ℤ) (hb : |b| ≤ T.q (T.d-s)) :
    T.Weighted u (T.origin i s) b
      (T.deck s t (fun r _ => T.markers i u r)) (T.cost s) := by
  induction s generalizing t b with
  | zero =>
    rw [T.cost_zero,T.deck_zero,← T.spot_eq,T.before_zero,zero_add]
    exact T.weight_node hu hs hb i
  | succ s ih =>
    have l := T.branch hi hu hs hb (ih (by omega) t) (a := 0) (.inr rfl)
      (by rw [zero_add,T.origin_left])
    rw [shift_zero] at l
    have r := T.branch hi hu hs hb (ih (by omega) (t+2^s)) (.inl rfl) (T.origin_right i s)
    have m : T.Weighted u (T.origin i (s+1)) b
        (shift (T.width s) (T.markers i u (s+1))) T.perNode := by
      apply (T.weight_node hu hs hb i).move
      rw [← T.before_next,T.spot_eq,sub_self,mul_zero,zero_add,sub_self]
      exact dvd_zero _
    rw [T.deck_step,T.cost_step]
    exact (l.add m).add r

theorem stock_weight {i : ℕ} (hi : i ≤ T.w.last) {σ : ℤ} (h : |σ| = 1) :
    T.Weighted (σ*eps i) (T.origin i T.d) 0 (T.stockMarks i σ) (T.cost T.d) :=
  T.weight_deck hi (by rw [abs_mul,h,eps_abs,one_mul]) le_rfl 0 0
    (by rw [abs_zero]; exact (T.qpos _).le)

/-- Even moving every marker would not reach one modulus. -/
theorem total_cost : ((T.w.last : ℤ)+1)*(T.cost T.d + T.cost T.d) < T.Q := by
  have a := T.w.base
  have b := T.w.big
  have c := T.w.cap (by decide : 6 ≤ 19)
  have d := T.Hbig
  have e := T.Hpos
  have l := T.Λbig
  have p := T.qpos T.d
  have r : ((T.w.last : ℤ)+1)*T.w.p ≤ T.w.B^2 := by
    rw [pow_two]
    exact mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have v : 1000*((T.w.last : ℤ)+1)*T.w.p*T.Λ ≤ T.w.N := by
    have h := mul_le_mul_of_nonneg_right r (show 0 ≤ T.Λ by omega)
    unfold Λ at *
    linarith only [h,c]
  have x : ((T.w.last : ℤ)+1)*(2*T.w.p-1)*48*T.H*T.Λ < T.A-1 := by
    have m := mul_le_mul_of_nonneg_left
      (show ((T.w.last : ℤ)+1)*(2*T.w.p-1)*48*T.Λ ≤ T.H-2 by
        linarith only [v,d,e,mul_nonneg (show 0 ≤ (T.w.last:ℤ)+1 by omega) (by omega : 0 ≤ T.Λ)])
      (show 0 ≤ T.H by omega)
    unfold A
    linarith only [m,e]
  apply lt_of_lt_of_le _ (T.grow T.d)
  have y := mul_lt_mul_of_pos_right x p
  unfold cost perNode
  rw [T.depth,Nat.cast_pow,Nat.cast_ofNat] at y
  linarith only [y]

end BDR.Lower.Tree
