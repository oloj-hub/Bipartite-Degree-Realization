import BDR.GridTerminalTests
import BDR.GridMixedProblem

/-!
# The contradiction for three mixed branches

The minimum gain controls the size of every tested correction.
The first terminal gives opposite signs. Depending on the case, the
second determinant vector comes from those same signs, a close pair
at the other terminal, or a reversible packet correction.
-/

namespace BDR.Sharp.GridBranches.Mixed

variable {n H q T P R : ℕ} {G : MarkedGrid n H q} {s : Shape} (W : Mixed G T P R s)

private theorem terminal_bounds (large : 4096 ≤ T) (small : 1000000*R ≤ T*T)
    {X : ℕ} (hx : X + 410*R ≤ P) (lx : T*T ≤ 10*X) :
    X ≤ T^3 ∧ (2:ℝ)^X ≤ W.p W.o / (↑(2^R:ℕ):ℝ)^410 ∧
    10*(2^R:ℕ)^130 ≤ 2^(2*T+X) := by
  refine ⟨?_,?_,?_⟩
  · have l := (W.raw (s.source s.anchorEdge)).2.1
    rw [s.anchor_left] at l
    have := W.bounds.low
    omega
  · have low : (2:ℝ)^P ≤ W.p W.o := by exact_mod_cast W.anchor_bounds.1
    rw [le_div_iff₀ (by positivity)]
    push_cast
    rw [← pow_mul, ← pow_add, mul_comm R]
    exact le_trans (pow_le_pow_right₀ (by norm_num) hx) low
  · refine le_trans (Nat.mul_le_mul_right _ (by decide : 10 ≤ 2^4)) ?_
    rw [← Nat.pow_mul, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- All three terminal alternatives contradict absence of a balanced exchange. -/
theorem contradiction (large : 4096 ≤ T) (wide : 2*T ≤ R) (small : 1000000*R ≤ T*T)
    (hq : 2^(3000*T) ≤ q) (no : ¬ G.HasExchange) {X Y : ℕ}
    (hx : X + 410*R ≤ P) (hy : Y + 410*R ≤ P)
    (lx : T*T ≤ 10*X) (ly : T*T ≤ 10*Y)
    (signs : ((W.sample s.secondEnd).A.stock (W.label s.secondEnd.val).row).Signs (X-2*T) Y)
    (cases : X = Y ∨
      ((W.sample s.thirdEnd).A.stock (W.label s.thirdEnd.val).row).Triples
        (Y-2*T) X (W.label s.thirdEnd.val).U ∨
      ∃ u : Fin (T/30) → ℕ, (∀ i, G.PacketScale W.row W.lo W.hi T s.thirdEnd (u i)) ∧
        (∀ i j, i < j → u i + T ≤ u j) ∧ (∀ i, u i ≤ X)) : False := by
  obtain ⟨_,_,tree,_,fail⟩ := W.failure_tree large wide hq no
  obtain ⟨x,smallX,manyX⟩ := W.terminal_bounds large small hx lx
  obtain ⟨y,smallY,manyY⟩ := W.terminal_bounds large small hy ly
  have base : (2:ℝ)^T ≤ (↑(2^R:ℕ):ℝ) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have one : PanelSigns G W.row W.lo W.hi s.secondEnd T X Y := by
    unfold HeightArray.stock at signs
    rw [(W.sample s.secondEnd).root] at signs
    exact (W.sample s.secondEnd).R.panel_signs (by omega) hq (W.raw s.secondEnd).1
      rfl rfl rfl (m := X-2*T) (by omega) (by omega) (by omega) signs
  rcases cases with rfl | triples | ⟨u,scales,sep,top⟩
  · exact one_terminal tree fail rfl (by omega) base smallX manyX one
  · have tr : PanelTriples G W.row W.lo W.hi s.thirdEnd T Y X (W.label s.thirdEnd.val).U := by
      unfold HeightArray.stock at triples
      rw [(W.sample s.thirdEnd).root] at triples
      have upper := (W.raw s.thirdEnd).2.1
      exact (W.sample s.thirdEnd).R.panel_triples (by omega) hq (W.raw s.thirdEnd).1
        rfl rfl rfl (m := Y-2*T) (by omega) (by omega) (by omega) (by omega) triples
    exact two_terminals tree fail rfl (by omega) base smallX smallY manyX manyY one tr
      s.distinct_ends (W.gain s.thirdEnd).1 s.third_incoming
  · exact packet_terminal tree fail rfl (by omega) base smallX smallY manyX one
      (W.packet_diffs large wide small u scales sep top)

end BDR.Sharp.GridBranches.Mixed
