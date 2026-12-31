import BDR.Lower.TreeWeight

/-!
# Zero net displacement prevents every transfer of markers

A move out of the first face and a move into it have opposite effects
on the ordinary sum. After applying the modular weight, both have
strictly positive cost. We add all costs before using the size bound.
-/
namespace BDR.Lower.Tree

variable (T : Tree)

def flow (i : ℕ) (gone came : Bag) :=
  came.sum - num came*T.origin i T.d - (gone.sum - num gone*T.origin i T.d)

theorem mark_unit (i : ℕ) (σ : ℤ) : UnitBag T.H (T.stockMarks i σ) :=
  T.deck_unit _ _ _ (dvd_refl _) (fun _ _ => T.marker_unit _ _ _)

theorem flow_unit {i : ℕ} {x y : Bag}
    (l : x ≤ T.stockMarks i 1) (r : y ≤ T.stockMarks i (-1)) :
    T.H ∣ T.flow i x y := by
  have a : T.H ∣ T.origin i T.d := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact dvd_sub (dvd_sub (((T.mark_unit _ _).sub r).sum) (dvd_mul_of_dvd_right a _))
    (dvd_sub (((T.mark_unit _ _).sub l).sum) (dvd_mul_of_dvd_right a _))

theorem flow_weight {i : ℕ} (hi : i ≤ T.w.last) {x y : Bag}
    (l : x ≤ T.stockMarks i 1) (r : y ≤ T.stockMarks i (-1)) :
    ∃ z, num x + num y ≤ z ∧ z ≤ T.cost T.d + T.cost T.d ∧
      T.H*T.Q ∣ -(T.q T.d)*(eps i*T.flow i x y) - T.H*z := by
  obtain ⟨u,lu,ru,eu⟩ := T.stock_weight hi (by decide : |(1:ℤ)| = 1) _ l
  obtain ⟨v,lv,rv,ev⟩ := T.stock_weight hi (by decide : |(-1:ℤ)| = 1) _ r
  refine ⟨u+v,add_le_add lu lv,add_le_add ru rv,?_⟩
  unfold flow
  convert dvd_add eu ev using 1
  · rfl
  · ring

theorem no_flow {x y : ℕ → Bag}
    (h : ∀ i ≤ T.w.last, x i ≤ T.stockMarks i 1 ∧ y i ≤ T.stockMarks i (-1))
    (e : pref (T.w.last+1) (fun i => eps i*T.flow i (x i) (y i)) = 0) :
    ∀ i ≤ T.w.last, x i = 0 ∧ y i = 0 := by
  choose! z l r q using fun i (hi : i < T.w.last+1) =>
    T.flow_weight (Nat.le_of_lt_succ hi) (h i (by omega)).1 (h i (by omega)).2
  have dv := pref_dvd q
  rw [pref_sub,pref_mul,pref_mul,e,mul_zero,zero_sub,dvd_neg] at dv
  have p : 0 < T.H := by have := T.Hpos; omega
  have v := (mul_dvd_mul_iff_left p.ne').mp dv
  have n (i) (hi : i < T.w.last+1) : 0 ≤ z i :=
    (add_nonneg (num_nn _) (num_nn _)).trans (l i hi)
  have u := pref_bound r
  rw [Nat.cast_add,Nat.cast_one] at u
  have w := small_multiple v (by rw [abs_of_nonneg (pref_nonneg n)]; exact u.trans_lt T.total_cost)
  intro i hi
  have d := pref_vanish n w i (Nat.lt_succ_of_le hi)
  have := l i (Nat.lt_succ_of_le hi)
  have := num_nn (x i)
  have := num_nn (y i)
  exact ⟨of_num_zero (by omega),of_num_zero (by omega)⟩

end BDR.Lower.Tree
