import BDR.GridMixed

/-!
# Selecting a determinant test in one representative

The growth contradiction forces one of three terminal conditions.
Restrict each witness to its required number of swaps before recording
the labels. Thus the only varying supply parameters are the two
binary exponents X and Y.
-/

namespace BDR.Sharp.GridBranches
open GridCommon GridGrowth

variable {n H q T a : ℕ} {G : MarkedGrid n H q}

/-- A tree of primary types with terminal witnesses in a single sample. -/
structure Trial (W : Sample G T a) (R : ℕ) where
  P : ℕ
  X : ℕ
  Y : ℕ
  pmax : P ≤ T^3
  room : T*T ≤ 10*X ∧ X+410*R ≤ P ∧ T*T ≤ 10*Y ∧ Y+410*R ≤ P
  s : Shape
  f : ℕ → Raw
  b : s.Bounds T P R f
  present : ∀ i, i ≤ s.size → (f i).Present W.A
  signs : (f 0).RootSigns W.A P R ∨ (f 1).RootSigns W.A P R
  second : (W.A.stock (f s.secondEnd.val).row).Signs (X-2*T) Y
  third : X = Y ∨ (W.A.stock (f s.thirdEnd.val).row).Triples (Y-2*T) X (f s.thirdEnd.val).U ∨
    (∃ τ : Fin (T/30) → ℕ,
      (∀ i, τ i ≤ 10*T ∧ W.A.u (f s.thirdEnd.val).row (τ i) ≤ X) ∧
      ∀ i j, i < j → W.A.u (f s.thirdEnd.val).row (τ i) + T ≤
        W.A.u (f s.thirdEnd.val).row (τ j))

private theorem trim_signs {s : Stock} {d k y : ℕ} (h : s.Signs k y) (le : d ≤ k) :
    s.Signs d y := by
  intro side
  obtain ⟨x, y, hx, hy, mem⟩ := h side
  let j := Fin.castLEEmb (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  exact ⟨x ∘ j, y ∘ j, hx.comp j.injective, hy.comp j.injective, fun i => mem (j i)⟩

private theorem trim_triples {s : Stock} {d k X U : ℕ} (h : s.Triples k X U) (le : d ≤ k) :
    s.Triples d X U := by
  obtain ⟨side, x, y, z, hx, hy, hz, gap, mem⟩ := h
  let j := Fin.castLEEmb (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  exact ⟨side, x ∘ j, y ∘ j, z ∘ j, hx.comp j.injective, hy.comp j.injective,
    hz.comp j.injective, fun i k => gap (j i) (j k), fun i => mem (j i)⟩

private theorem terminal_choice (d : GridGrowth.Data T) :
    ∃ x y X Y, d.L ≤ x ∧ x ≤ d.R ∧ d.L ≤ y ∧ y ≤ d.R ∧ d.Allowed X ∧ d.Allowed Y ∧
      (d.stock x).Signs (X-2*T) Y ∧
      (X = Y ∨ (d.stock y).Triples (Y-2*T) X (d.U y) ∨ d.Scales y X) := by
  by_contra none
  apply GridGrowth.contradiction d
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x Y k xl xr ay signs hk
    exact none ⟨x, x, Y, Y, xl, xr, xl, xr, ay, ay,
      trim_signs signs (by omega), Or.inl rfl⟩
  · intro x y X Y k l xl xr yl yr ax ay signs hk triples hl
    exact none ⟨x, y, X, Y, xl, xr, yl, yr, ax, ay,
      trim_signs signs (by omega), Or.inr (Or.inl (trim_triples triples (by omega)))⟩
  · intro x y Y X k xl xr yl yr ay ax signs hk scales
    exact none ⟨x, y, X, Y, xl, xr, yl, yr, ax, ay,
      trim_signs signs (by omega), Or.inr (Or.inr scales)⟩

/-- A sample satisfying the trajectory exclusions supplies a trial. -/
theorem trial (W : Sample G T a) (tests : Tests T (gridDepth T n) (T^5) W.A.u)
    (ht : 4096 ≤ T) (small : commonConstant * gridDepth T n < T^2) :
    Nonempty (Trial W (rho (gridDepth T n)*T)) := by
  have large : 30 ≤ T := by omega
  have pos : 1 ≤ gridDepth T n := by unfold gridDepth; omega
  have room := scale_room pos small
  obtain ⟨r⟩ := common_rows W.reg large pos le_rfl small tests
  obtain ⟨A⟩ := choose_anchor r W.reg W.B.bins room
  obtain ⟨E⟩ := W.A.enclosingTypes r large A.high
  let d := E.toData W.reg large A.separation
    (show 820 * rho (gridDepth T n) ≤ T by omega)
  obtain ⟨x, y, X, Y, xl, xr, yl, yr, ax, ay, second, third⟩ := terminal_choice d
  obtain ⟨w⟩ := build W.B A E W.reg room xl xr yl yr
  have le : T + A.P ≤ T^3 := (E.gain x xl xr).1.trans (E.gain_le_cube large xl xr)
  refine ⟨⟨A.P, X, Y, by omega, ?_, w.shape, w.label, w.bounds, w.present,
    w.root_signs, ?_, ?_⟩⟩
  · rw [← Nat.mul_assoc]
    exact ⟨ax.1, ax.2, ay.1, ay.2⟩
  · rw [w.terminal_labels.1]
    exact second
  · rw [w.terminal_labels.2.1, w.terminal_labels.2.2.2]
    exact third

end BDR.Sharp.GridBranches
