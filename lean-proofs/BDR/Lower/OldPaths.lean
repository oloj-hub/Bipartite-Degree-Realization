import BDR.Lower.OnlyOldEnd

/-!
# The two paths at the inherited end

Call the path of smaller oriented height the lower path. One of the
two actual initial heights must be above all its columns, since
their mean is fixed. This will determine the number of its columns
modulo the fresh modulus, on both boards at once.
-/
namespace BDR.Lower.Plan
open Multiset
variable (p : Plan) (c : Wing)

def lower := if c.back then p.gapA c.old else p.gapB c.old
def upper := if c.back then p.gapB c.old else p.gapA c.old
def ceiling := if c.back then -p.top c.old else p.bottom c.old
def centers (i : ℕ) := p.colBlock i (p.reference.ay i) + p.colBlock i (p.reference.byCol i)

theorem old_paths (h : p.Ranked c) :
    p.A₀.Y c.old+p.B₀.Y c.old = p.lower c+(p.upper c+p.centers c.old) := by
  simp only [A₀,B₀,pathA,pathB,if_pos h.old,lower,upper,centers]
  split <;> ac_rfl

theorem centers_size {i : ℕ} (h : i < p.f) : num (p.centers i) ≤ 2*p.R := by
  rw [centers,num_add,(p.col_band (p.ref_size.A i h.le) i).1,
    (p.col_band (p.ref_size.B i h) i).1]
  have := p.coarse
  have := p.W_le_R
  omega

theorem centers_le {i : ℕ} (h : i < p.f) : p.centers i ≤ p.A₀.Y i+p.B₀.Y i := by
  simp only [centers,A₀,B₀,pathA,pathB,if_pos h]
  exact add_le_add (le_add_right _ _) (le_add_right _ _)

theorem lower_dvd : p.modulus c.fresh ∣ num (p.lower c) := by
  simp only [lower,gapA,gapB]
  split_ifs <;> simp only [num_zero,across_count] <;> first | exact dvd_zero _ | exact p.modK _ _

theorem lower_height {x : ℤ} (hx : x ∈ p.lower c) : c.η*x ≤ p.ceiling c := by
  have := p.gp
  simp only [lower,gapA,gapB] at hx
  simp only [Wing.η,ceiling]
  split
  · rename_i e
    rw [if_pos e] at hx
    split at hx
    · have := p.across_band hx
      omega
    · simp at hx
  · rename_i e
    rw [if_neg e] at hx
    split at hx
    · have v := p.across_band hx
      rw [low] at v
      omega
    · simp at hx

theorem paths_band (h : p.Ranked c) (s : Bag) (e : s ≤ p.lower c ∨ s ≤ p.upper c) :
    ∃ y, |y| ≤ p.R ∧ s ≤ p.across c.old y := by
  have z : s ≤ p.gapA c.old ∨ s ≤ p.gapB c.old := by
    unfold lower upper at e
    split at e
    · exact e
    · exact Or.symm e
  rcases z with v|v
  · rw [gapA,if_pos h.old] at v
    exact ⟨_,p.top_abs _ h.old,v⟩
  · refine ⟨_,p.low_abs _ h.old,?_⟩
    rw [gapB] at v
    split at v
    · exact v
    · exact v.trans (zero_le _)

theorem Validated.mean {p : Plan} {c : Wing} {a b : Layout} (h : p.Validated a b p.g)
    (e : p.Ranked c) :
    2*p.ceiling c < c.η*yAt (c.start a) + c.η*yAt (c.start b) := by
  have u := e.bound
  have v := e.lt.trans u
  have := p.gp
  have := p.sizes
  simp only [ceiling,Wing.old,Wing.start,Wing.η]
  split
  · have t := y_total (h.sum_before (i := c.hi+1) (by omega))
    rw [(p.a_after u).2,(p.b_before u).2] at t
    rw [top] at t ⊢
    omega
  · have t := y_total (h.sum_turn v.le)
    rw [(p.a_turn v.le).2,top] at t
    have w : 0 ≤ yAt (p.B₀.turn c.lo) := num_nn _
    rcases Nat.eq_zero_or_pos c.lo with l|l
    · rw [l,bottom_zero] at t ⊢
      rw [l] at w
      omega
    · rw [(p.b_turn l v.le).2,low] at t
      omega

end BDR.Lower.Plan
