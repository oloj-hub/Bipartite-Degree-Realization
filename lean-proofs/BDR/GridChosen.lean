import BDR.GridDescent
import BDR.GridSeparation

/-!
# Choosing the primary bins in a representative

Fix a single bin at every interior row and positive time. The choices
simultaneously provide the actual swaps, the count estimates, and the
strict two-step inequality for the primary gain. The choice of a bin
precedes all choices of trajectories.
-/

namespace BDR.Sharp

variable {n H q a T : ℕ} {G : MarkedGrid n H q}

namespace HeightArray

/-- Binary exponents and their witnessing offers on the initial interval. -/
structure Chosen (A : HeightArray G T) where
  U : ℕ → ℕ → ℕ
  N : ℕ → ℕ → ℕ
  bins : GridCommon.Bins T (T^5) A.u U N
  offers : ∀ i t, 0 < i → i+1 < T^5 → 0 < t → t ≤ 8*T →
    U i t ≤ A.u i t ∧ N i t ≤ Nat.clog 2 n ∧
    2^(A.mu i t) ≤ 4 * (Nat.clog 2 n + 1) * 2^(N i t) ∧
    G.Primary (i+1) (A.I (12*T)).left (A.I (12*T)).right (2^(U i t)) (2^(N i t)) ∧
    ∀ sign, G.Swaps (i+1) (A.I (12*T)).left (A.I (12*T)).right
      ((2^(A.mu i t)+1)/2) (2^(U i t)) (2^(A.u i t)) sign

theorem exists_chosen (A : HeightArray G T) (R : Representative G T a)
    (hq : 2^(3000*T) ≤ q) (root : A.I (12*T) = R.panelInterval R.b)
    (no : ¬G.HasExchange) : Nonempty (Chosen A) := by
  have all (i t : ℕ) : ∃ e m : ℕ, 0 < i → i+1 < T^5 → 0 < t → t ≤ 8*T →
      e ≤ A.u i t ∧ m ≤ Nat.clog 2 n ∧
      2^(A.mu i t) ≤ 4 * (Nat.clog 2 n + 1) * 2^m ∧
      G.Primary (i+1) (A.I (12*T)).left (A.I (12*T)).right (2^e) (2^m) ∧
      ∀ sign, G.Swaps (i+1) (A.I (12*T)).left (A.I (12*T)).right
        ((2^(A.mu i t)+1)/2) (2^e) (2^(A.u i t)) sign := by
    by_cases ok : 0 < i ∧ i+1 < T^5 ∧ 0 < t ∧ t ≤ 8*T
    · obtain ⟨e,m,h⟩ := A.primary ok.1 ok.2.1 ok.2.2.1 (by omega)
      exact ⟨e,m,fun _ _ _ _ => h⟩
    · exact ⟨0,0,fun hi hj ht hu => (ok ⟨hi,hj,ht,hu⟩).elim⟩
  choose U N offers using all
  refine ⟨⟨U,N,?_,offers⟩⟩
  constructor
  · intro x t lo hi ht hu
    exact (offers x t (by omega) (by omega) ht hu).1
  · intro x t lo hi ht hu
    exact (A.primary_count (offers x t (by omega) (by omega) ht hu).2.2.1).1
  · intro x y t lo hi ht near eq
    obtain ⟨he,hm,size,p,_⟩ := offers x (t+2) (by omega) (by omega) (by omega) ht
    exact A.drop_bin R hq root no lo hi (by omega) near eq he hm size p

end HeightArray

end BDR.Sharp
