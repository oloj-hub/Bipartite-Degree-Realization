import BDR.Lower.TreeBudget

/-! # Computing the scale recurrence and the tree intervals -/
namespace BDR.Lower.GenTree
open BDR.Machine
variable {E : Env} {T : E → Tree} {n i : E → ℕ}
theorem recurrence {z : E → ℤ} (a : ZVal E z) (b : Val E n)
    (h : ∀ x, 3 ≤ z x) (size : Small E (fun x => (z x ^ n x).toNat)) :
    ZVal E (fun x => U (z x) (n x+1)) := by
  let f (x : E) (t : ℕ) :=
    pair (signed (U (z x) t)) (signed (U (z x) (t+1)))
  have initial : Can E (fun x => f x 0) := by
    simp only [f,U]
    exact Can.fixed _ _
  have fit : Fits E n f := by
    refine ⟨_,((Poly.const 10).mul size).add (Poly.const 10),?_⟩
    intro x t ht
    have p := h x
    have d := (U_upper p t).trans (pow_le_pow_right₀ (by omega) ht.le)
    have u := U_grow p t
    simp only [f,signed,pair_length,num_length]
    omega
  have c : Can E (fun x => f x (n x)) := by
    apply Can.iter f b initial fit
    intro D r t _ _ cur
    dsimp only [f] at cur ⊢
    have l : ZVal D (fun x => U (z (r x)) (t x)) := ZVal.of_can cur.left
    have u : ZVal D (fun x => U (z (r x)) (t x+1)) := ZVal.of_can cur.right
    have y : ZVal D (fun x => U (z (r x)) (t x+2)) :=
      (((a.pull r).mul u).sub l).congr (fun x => (U_step _ _).symm)
    exact u.can.join y.can
  dsimp only [f] at c
  exact ZVal.of_can c.right

end BDR.Lower.GenTree
