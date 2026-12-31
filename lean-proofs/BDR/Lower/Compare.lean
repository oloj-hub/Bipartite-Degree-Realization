import BDR.Lower.Allowance

/-! # A comparison is exact despite the allowed error -/
namespace BDR.Lower
variable {w : Walk} {s : Grid} {i t : ℕ}

theorem Vanishes.paid (v : w.Valid) (z : QuietEnds w s) (h : Vanishes w s) :
    charge w (pay w s) = 0 := by
  rw [pay_charge,← charge_terminal,h.enter v z _ le_rfl,h.score_zero]
  ring

theorem Vanishes.ends (v : w.Valid) (z : QuietEnds w s) (h : Vanishes w s) :
    expected w s w.last 0 = 0 ∧ expected w s (w.last+1) 0 = 0 := by
  have f := (pay_quiet z).terminal (h.paid v z)
  simp [expected_zero,f.1,f.2,reserve]

theorem Vanishes.begin_ok (v : w.Valid) (s₀ : SignedSteps w s) (h : Vanishes w s)
    (hi : i ≤ w.last+1) : 0 ≤ expected w s i 0 := by
  have z := s₀.quiet v
  obtain ⟨u,u',_⟩ := expected_out z
  obtain ⟨e,e'⟩ := h.ends v z
  by_cases b : i < 2 ∨ w.last ≤ i
  · rcases (show i = 0 ∨ i = 1 ∨ i = w.last ∨ i = w.last+1 by omega) with rfl|rfl|rfl|rfl <;> omega
  have t := v.times
  have g := (s₀.limited v).small (i := i-2) (t := w.p) (by omega) le_rfl
  have f := h.enter v z i hi
  rw [gap_end,gap_end,show i-2+2 = i by omega] at g
  have gg := w.unit
  rw [expected,pay_gap]
  change 0 ≤ pad w i 0 + w.g*(4*w.N*entering w s i+entering w (tune w s) i)
  rw [f,mul_zero,zero_add,show pad w i 0 = w.g*w.N by simp only [pad,if_true,reserve,if_neg b],← mul_add]
  exact mul_nonneg (by omega) (by have := abs_le.mp (show |entering w (tune w s) i| ≤ w.N by
                                 have := w.Nbig; omega); omega)

theorem Vanishes.nonneg (v : w.Valid) (s₀ : SignedSteps w s) (h : Vanishes w s)
    (hi : i < w.last) (ht : t ≤ w.p) : 0 ≤ expected w s i t := by
  rcases t with _ | k
  · exact h.begin_ok v s₀ (by omega)
  by_cases final : k+1 = w.p
  · rw [final,expected_end v]
    exact h.begin_ok v s₀ (by omega)
  obtain ⟨u,r⟩ := (s₀.limited v).small hi ht
  have gg := w.unit
  have n := w.Nbig
  have := neg_le_abs (gap w (tune w s) i (k+1))
  have := neg_le_abs (gap w s i (k+1))
  have a : -w.N ≤ gap w (tune w s) i (k+1) := by omega
  have b : -w.N+1 ≤ 4*gap w s i (k+1) := by omega
  rw [expected,pay_gap]
  simp only [pad,Nat.succ_ne_zero,if_false,if_neg final,Nat.add_sub_cancel]
  split
  · rename_i need
    rw [h i hi k ht need,mul_zero,zero_add,← mul_add]
    exact mul_nonneg (by omega) (by omega)
  · rw [← mul_add]
    apply mul_nonneg (by omega)
    linarith only [a,mul_le_mul_of_nonneg_left b (by omega : 0 ≤ w.N)]

theorem zero_score (lim : Limited w s w.B) (z : charge w (pay w s) = 0) :
    score w s = 0 := by
  have h := lim.score_le
  rw [← pow_succ] at h
  change |score w s| ≤ w.B^6 at h
  have l := w.cap (by decide : 6 ≤ 19)
  have n := w.Nbig
  have q := w.unit
  rw [pay_charge] at z
  have e := (mul_eq_zero.mp z).resolve_left (by omega)
  exact small_multiple (a := w.N) ⟨-4*charge w s,by linarith⟩ (by omega)

theorem recover_signs (v : w.Valid) (s₀ : SignedSteps w s)
    (z : charge w (pay w s) = 0)
    (c : ∀ i < w.last, ∀ t < w.p, -w.g ≤ expected w s i (t+1)) : w.Possible := by
  have l := s₀.limited v
  refine (vanish_of_nonneg ?_ (zero_score l z)).complete v s₀
  intro i hi t ht h
  have b : pad w i (t+1) ≤ w.g*w.N := by
    have := w.unit
    have := w.Nbig
    have e : 0 ≤ w.g*w.N := mul_nonneg (by omega) (by omega)
    simp only [pad,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,if_pos h,reserve]
    split_ifs <;> omega
  obtain ⟨_,y⟩ := l.small hi (show t+1 ≤ w.p from ht)
  have := le_abs_self (gap w (tune w s) i (t+1))
  have gg := w.unit
  have n := w.Nbig
  have u : gap w (tune w s) i (t+1) ≤ w.N := by omega
  specialize c i hi t ht
  rw [expected,pay_gap] at c
  by_contra bad
  have p : 4*w.N*gap w s i (t+1) ≤ -4*w.N := by
    linarith only [mul_le_mul_of_nonneg_left (show gap w s i (t+1) ≤ -1 by omega)
      (show 0 ≤ 4*w.N by omega)]
  have r : 4*w.N*gap w s i (t+1) + gap w (tune w s) i (t+1) ≤ -w.N-2 := by omega
  linarith only [c,b,mul_le_mul_of_nonneg_left r (show 0 ≤ w.g by omega),gg.1]

end BDR.Lower
