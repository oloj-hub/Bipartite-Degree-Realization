import BDR.Lower.StripCol

/-!
# Passing a bound from one axis to the other

Write R and C for the changes of the coordinate sums on one matrix.
The sum of their totals has absolute value at most E. Tight cuts
give a one-sided bound on each line. Consequently, a uniform bound
on one axis bounds every line of the other. We use this twice to
remove a strip.
-/
namespace BDR.Lower

def Controls (n : ℕ) (E : ℤ) (a b : ℕ → ℤ) :=
  ∀ K : ℤ, 0 ≤ K → (∀ i < n, |a i| ≤ K) → ∀ i < n, |b i| ≤ n*(K+E)

structure Coupled (n : ℕ) (E : ℤ) (R C : ℕ → ℤ) : Prop where
  pos : 0 ≤ E
  row : Controls n E C R
  col : Controls n E R C

variable {n : ℕ} {E : ℤ} {R C : ℕ → ℤ}

theorem pref_part_le {f : ℕ → ℤ} (a : ∀ j < n, 0 ≤ f j) {i : ℕ} (h : i < n) :
    f i ≤ pref n f :=
  Finset.single_le_sum (f := f) (fun _ hj => a _ (Finset.mem_range.mp hj))
    (Finset.mem_range.mpr h)

theorem controls_with_error {n : ℕ} {E : ℤ} {a b : ℕ → ℤ} (e : 0 ≤ E)
    (p : ∀ i < n, -E ≤ b i) (h : pref n b ≤ |pref n a|+E) :
    Controls n E a b := by
  intro K k u i hi
  have m := pref_part_le (f := fun j => b j + E) (fun j hj => by have := p _ hj; omega) hi
  rw [pref_plus,pref_const] at m
  have w : E ≤ (n:ℤ)*(K+E) :=
    (show E ≤ K+E by omega).trans (le_mul_of_one_le_left (by omega) (by omega))
  rw [abs_le]
  constructor
  · have := p i hi; omega
  · linarith only [m,h,pref_abs u]

theorem coupled_with_error {n : ℕ} {E : ℤ} {R C : ℕ → ℤ}
    (e : 0 ≤ E) (r : ∀ i < n, R i ≤ E) (c : ∀ i < n, -E ≤ C i)
    (h : |pref n R + pref n C| ≤ E) : Coupled n E R C := by
  rw [abs_le] at h
  refine ⟨e,?_,controls_with_error e c (by have := neg_le_abs (pref n R); omega)⟩
  have v := controls_with_error (a := C) (b := fun i => -R i) e
    (fun i hi => by have := r _ hi; omega)
    (by rw [pref_neg]; have := le_abs_self (pref n C); omega)
  intro K k u i hi
  simpa only [abs_neg] using v K k u i hi

theorem Coupled.flipped (h : Coupled n E R C) :
    Coupled n E (fun i => -R i) (fun i => -C i) := by
  exact ⟨h.pos,by simpa only [Controls,abs_neg] using h.row,
    by simpa only [Controls,abs_neg] using h.col⟩

namespace Strip
variable (s : Strip)

/-- Controlling the uniform columns first allows recovery of the two
row counts. The resulting tighter bound on the rows fixes the columns. -/
theorem control (h : Coupled n E R C) (a : (n:ℤ) ≤ s.U) (b : E ≤ s.U)
    (x : ∀ i < n, |R i| ≤ 10*s.U^2*s.q → |R i| ≤ 2*s.U^2)
    (y : ∀ i < n, |C i| ≤ 4*s.U*s.q) :
    (∀ i < n, |R i| ≤ 10*s.U^2*s.q) ∧ (∀ i < n, |C i| ≤ 10*s.U^3) := by
  have p := s.u
  have q := s.pos
  have g := h.pos
  have j : 0 ≤ 4*s.U*s.q := by positivity
  have r (i) (hi : i < n) : |R i| ≤ 10*s.U^2*s.q := by
    apply (h.row _ j y i hi).trans
    apply (mul_le_mul a (add_le_add le_rfl b) (by omega) p).trans
    linarith only [mul_le_mul_of_nonneg_left s.many (sq_nonneg s.U),sq_nonneg s.U]
  refine ⟨r,fun i hi => ?_⟩
  apply (h.col _ (by positivity) (fun k hk => x k hk (r _ hk)) _ hi).trans
  apply (mul_le_mul a (add_le_add le_rfl b) (by positivity) p).trans
  linarith only [s.cube,sq_nonneg s.U]

end Strip
end BDR.Lower
