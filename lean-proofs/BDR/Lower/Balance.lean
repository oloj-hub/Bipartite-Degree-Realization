import BDR.Lower.Drift

/-!
# What the terminal balance forces

We compare the observed slack with that in the reference filling.
Their difference is obtained by summing the changes along the two
axes. At the end of A this gives the equation that fixes the markers.
-/
namespace BDR.Lower.Tree.Ledger
variable {T : Tree} (l : Ledger T) {i : ℕ}

theorem compare_one (h : i < T.w.last) :
    l.a (i+2) - expected T.w T.w.len (i+2) 0 =
    l.a i - expected T.w T.w.len i 0 + l.diff i - l.diff (i+1) := by
  rw [(l.pass _ h).ends,(T.built T.refLimited h).val,defect,defect,
    l.x_sum h.le,l.y_sum h,l.numbers i h.le,l.y_count h]
  ring

theorem compare_all (h : i ≤ T.w.last+1) :
    l.a i - expected T.w T.w.len i 0 = T.w.g + past l.diff i - past l.diff (i+1) := by
  obtain ⟨a,b,_⟩ := expected_out (T.refSigned.quiet T.ok)
  exact past_rec (a := fun j => l.a j - expected T.w T.w.len j 0)
    (by rw [l.start,a,sub_zero]) (by rw [l.second,b,sub_zero])
    l.diff_zero (fun _ hj => l.compare_one hj) i h

theorem entry (h : i ≤ T.w.last+1) :
    l.a i = T.w.g + reserve T.w i + past l.move i - past l.move (i+1) +
      entering T.w (T.distance l.δ) i + entering T.w (T.change l.δ l.s) i := by
  have e := l.compare_all h
  unfold diff at e
  simp only [expected_zero,entering_eq,past_sub,past_add] at e
  rw [entering_eq,entering_eq]
  linarith only [e]

theorem balance : pref (T.w.last+1) (fun j => eps j*l.move j) +
    charge T.w (T.distance l.δ) + charge T.w (T.change l.δ l.s) = 0 := by
  have e := l.entry (le_refl (T.w.last+1))
  rw [l.finish,charge_terminal,charge_terminal,show reserve T.w (T.w.last+1) = 0 by
    simp [reserve]] at e
  rw [← past_alt,show eps (T.w.last+1) = 1 by simp [Walk.last,eps]; omega,one_mul]
  linarith only [e]

theorem low_divisible : T.H ∣ charge T.w (T.change l.δ l.s) := by
  have m : T.H ∣ pref (T.w.last+1) (fun j => eps j*l.move j) := by
    apply pref_dvd
    intro j hj
    have a := l.uses j (Nat.le_of_lt_succ hj)
    exact dvd_mul_of_dvd_right (T.flow_unit a.leave a.enter) _
  have d : T.H ∣ charge T.w (T.distance l.δ) := by
    apply pref_dvd
    intro j _
    apply dvd_mul_of_dvd_right
    apply pref_dvd
    intro k _
    exact dvd_mul_of_dvd_right (dvd_sub (T.center_unit _ _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) _
  rw [show charge T.w (T.change l.δ l.s) =
    -(pref (T.w.last+1) (fun j => eps j*l.move j) + charge T.w (T.distance l.δ)) by
      linarith only [l.balance]]
  exact dvd_neg.mpr (dvd_add m d)

theorem decoded : charge T.w (pay T.w l.s) = 0 ∧
    ∀ b ≤ 1, byAxis T.w b (T.distance l.δ) = 0 :=
  T.separate_changes l.small l.limited l.low_divisible

theorem locked (h : i ≤ T.w.last) : (l.pick i).gone = 0 ∧ (l.pick i).came = 0 := by
  apply T.no_flow (x := fun j => (l.pick j).gone) (y := fun j => (l.pick j).came)
    (fun j hj => ⟨(l.uses j hj).leave,(l.uses j hj).enter⟩) _ _ h
  have u := charge_abs (T.change_limited l.small l.limited)
  have z := small_multiple l.low_divisible (by linarith only [u,T.spare,T.Hpos])
  have e := l.balance
  rw [charge_axes,l.decoded.2 0 (by decide),l.decoded.2 1 le_rfl,z,sub_self,add_zero,add_zero] at e
  exact e

theorem no_move (h : i ≤ T.w.last) : l.move i = 0 := by
  simp [move,flow,(l.locked h).1,(l.locked h).2]

theorem no_past (h : i ≤ T.w.last+2) : past l.move i = 0 := by
  apply pref_zeros
  intro j hj
  apply l.no_move
  omega

end BDR.Lower.Tree.Ledger
