import BDR.GridTrialMix

/-! # A large family of common-row samples gives an ordered test -/

namespace BDR.Sharp.GridBranches
open GridCommon

theorem mixed_obstruction {n H q T : ℕ} {G : MarkedGrid n H q}
    (ht : 4096 ≤ T) (hq : 2^(3000*T) ≤ q)
    (small : commonConstant * gridDepth T n < T^2)
    (S : Finset ℕ) (F : ∀ a ∈ S, Sample G T a)
    (tests : ∀ a (ha : a ∈ S), Tests T (gridDepth T n) (T^5) (F a ha).A.u)
    (many : 2^(9*T) < S.card) :
    ∃ R P X Y s, ∃ M : Mixed G T P R s,
      2*T ≤ R ∧ 1000000*R ≤ T*T ∧ X+410*R ≤ P ∧ Y+410*R ≤ P ∧
      T*T ≤ 10*X ∧ T*T ≤ 10*Y ∧
      ((M.sample s.secondEnd).A.stock (M.label s.secondEnd.val).row).Signs (X-2*T) Y ∧
      (X = Y ∨ ((M.sample s.thirdEnd).A.stock (M.label s.thirdEnd.val).row).Triples
        (Y-2*T) X (M.label s.thirdEnd.val).U ∨
        ∃ u : Fin (T/30) → ℕ, (∀ i, G.PacketScale M.row M.lo M.hi T s.thirdEnd (u i)) ∧
          (∀ i j, i < j → u i + T ≤ u j) ∧ (∀ i, u i ≤ X)) := by
  let R := rho (gridDepth T n)*T
  have wide : 2*T ≤ R := Nat.mul_le_mul_right T (by unfold rho; omega)
  have bound : 1000000*R ≤ T*T := by
    unfold R
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (scale_room (by unfold gridDepth; omega) small).le
  obtain ⟨P,X,Y,s,M,⟨lx,hx,ly,hy⟩,one,two⟩ := mix_trials ht hq
    ((show T ≤ 2*T by omega).trans wide) many F
    (fun a ha => Classical.choice (trial _ (tests a ha) ht small))
  refine ⟨R,P,X,Y,s,M,wide,bound,hx,hy,lx,ly,one,?_⟩
  rcases two with eq|pairs|⟨times,info,sep⟩
  · exact Or.inl eq
  · exact Or.inr (Or.inl pairs)
  · refine Or.inr (Or.inr ⟨fun i => (M.sample s.thirdEnd).A.u (M.label s.thirdEnd.val).row
        (times i),?_,sep,fun i => (info i).2⟩)
    intro i
    exact (M.sample s.thirdEnd).packet_scale hq (M.raw s.thirdEnd).1 (info i).1

end BDR.Sharp.GridBranches
