import BDR.Lower.GuardTile

/-!
# Removing both strips

For each line, the row and column tests have a conclusion P about
the original core. The hypotheses of the tests are proved jointly,
using balance over the entire set of lines.
-/
namespace BDR.Lower

def Strip.XTest (s : Strip) (z : ℤ) (P : Prop) :=
  |z| ≤ 10*s.U^2*s.q → |z| ≤ 2*s.U^2 ∧ P
def Strip.YTest (s : Strip) (z : ℤ) (P : Prop) :=
  |z| ≤ 4*s.U*s.q ∧ (|z| ≤ 10*s.U^3 → P)

namespace Strip
variable (s : Strip)

theorem pass_tests {R C : ℕ → ℤ} {n : ℕ} {E : ℤ} {X Y : ℕ → Prop}
    (h : Coupled n E R C) (a : (n:ℤ) ≤ s.U) (b : E ≤ s.U)
    (p : ∀ i < n, s.XTest (R i) (X i)) (q : ∀ i < n, s.YTest (C i) (Y i)) :
    (∀ i < n, X i) ∧ (∀ i < n, Y i) := by
  obtain ⟨r,c⟩ := s.control h a b (fun i hi u => (p i hi u).1) (fun i hi => (q i hi).1)
  exact ⟨fun i hi => (p i hi (r i hi)).2,fun i hi => (q i hi).2 (c i hi)⟩

theorem xtest_zero {P : Prop} (p : P) : s.XTest 0 P :=
  fun _ => ⟨by rw [abs_zero]; positivity,p⟩

theorem ytest_zero {P : Prop} (p : P) : s.YTest 0 P := by
  have := s.u
  have := s.pos
  exact ⟨by rw [abs_zero]; positivity,fun _ => p⟩

end Strip

namespace Guard
variable (G : Guard)
def XTest (z : ℤ) (P : Prop) := G.high.XTest z (G.low.XTest z P)
def YTest (z : ℤ) (P : Prop) := G.high.YTest z (G.low.YTest z P)

theorem pass_tests {R C : ℕ → ℤ} {n : ℕ} {E : ℤ} {X Y : ℕ → Prop}
    (h : Coupled n E R C) (a : (n:ℤ) ≤ G.low.U) (b : E ≤ G.low.U)
    (p : ∀ i < n, G.XTest (R i) (X i)) (q : ∀ i < n, G.YTest (C i) (Y i)) :
    (∀ i < n, X i) ∧ (∀ i < n, Y i) := by
  have v := G.high.pass_tests h (a.trans G.grows) (b.trans G.grows)
    (X := fun i => G.low.XTest (R i) (X i)) (Y := fun i => G.low.YTest (C i) (Y i)) p q
  exact G.low.pass_tests h a b v.1 v.2

theorem xtest_zero {P : Prop} (p : P) : G.XTest 0 P :=
  G.high.xtest_zero (G.low.xtest_zero p)
theorem ytest_zero {P : Prop} (p : P) : G.YTest 0 P :=
  G.high.ytest_zero (G.low.ytest_zero p)

variable {p q : Stock} {x y : Bag} {a b c d z : ℤ} {P : Prop}

theorem rows (A : Bounded G.L p) (B : Bounded G.L q)
    (ea : 0 ≤ a) (eb : 0 ≤ b) (ec : 0 ≤ c) (ed : 0 ≤ d)
    (e : Recount (G.stockX a b p) (G.stockX c d q) x y z)
    (finish : ∀ u v, Recount p q u v z →
      x = G.withEnds a b u → y = G.withEnds c d v → P) : G.XTest z P := by
  intro h
  have m := G.dim
  obtain ⟨r,l,t,w,hx,hy⟩ := G.high.restore_rows ⟨m.1.trans m.2.1,m.2.2⟩ eb ed
    (G.front_row_light A _) (G.front_row_light B _) e h
  refine ⟨r,fun k => ?_⟩
  have v := w.reflected G.w
  rw [leadX_flip,leadX_flip] at v
  obtain ⟨s,u,j,g,hl,ht⟩ := G.low.restore_rows ⟨G.size,G.fits⟩ ea ec
    (A.flip.grow G.fits).light (B.flip.grow G.fits).light v (by rwa [abs_neg])
  have f := g.reflected G.L
  rw [reflect_reflect,reflect_reflect,neg_neg] at f
  rw [abs_neg] at s
  refine ⟨s,finish _ _ f ?_ ?_⟩
  · have h₀ := congrArg (rev G.w) hl
    rw [rev_rev,G.undoX] at h₀
    rw [hx,h₀,Strip.moreX,withEnds,extendX,W,add_assoc (copies a 0) (G.frontX _)]
  · have h₀ := congrArg (rev G.w) ht
    rw [rev_rev,G.undoX] at h₀
    rw [hy,h₀,Strip.moreX,withEnds,extendX,W,add_assoc (copies c 0) (G.frontX _)]

theorem cols (A : Bounded G.L p) (B : Bounded G.L q)
    (e : Recount (G.stockY p) (G.stockY q) x y z)
    (finish : ∀ u v, Recount p q u v z → x = G.extendY u → y = G.extendY v → P) :
    G.YTest z P := by
  have m := G.dim
  have r := G.front_col_bound A
  have t := G.front_col_bound B
  refine ⟨G.high.column_limit ⟨m.1,m.2.1.trans m.2.2⟩ r t e,fun h => ?_⟩
  obtain ⟨l,j,s,hx,hy⟩ := G.high.restore_cols m.1 r t e h
  have v := s.reflected G.h
  rw [leadY_flip,leadY_flip] at v
  have r' := A.flip.grow G.fits
  have t' := B.flip.grow G.fits
  have y₀ := G.low.column_limit ⟨G.size,G.fits⟩ r' t' v
  rw [abs_neg] at y₀
  refine ⟨y₀,fun k => ?_⟩
  obtain ⟨u,z',g,hl,hj⟩ := G.low.restore_cols G.size r' t' v (by rwa [abs_neg])
  have f := g.reflected G.L
  rw [reflect_reflect,reflect_reflect,neg_neg] at f
  refine finish _ _ f ?_ ?_
  · have h₀ := congrArg (rev G.h) hl
    rw [rev_rev,G.undoY] at h₀
    rw [hx,h₀]; rfl
  · have h₀ := congrArg (rev G.h) hj
    rw [rev_rev,G.undoY] at h₀
    rw [hy,h₀]; rfl

end Guard
end BDR.Lower
