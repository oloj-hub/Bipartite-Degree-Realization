import BDR.Lower.InsideGroups

/-!
# The rows away from a middle group

On either side of X k the interior groups have smaller rank.
Their total size, even on one path receiving all occurrences, is
small compared with the central vertical step.
-/
namespace BDR.Lower.Plan

structure Short (p : Plan) (k i j : ℕ) : Prop where
  pos : 0 < k
  mid : k < p.f
  order : i < j
  stop : j ≤ p.f
  small : ∀ t, i < t → t < j → rank p.d t < rank p.d k

namespace Short
variable {p : Plan} {k i j : ℕ} {a : Layout} (s : p.Short k i j)
include s

theorem small_rows (e : p.Included a) :
    1000000*num (seg (i+1) j a.X) ≤ p.V k := by
  apply p.shrink (p.count_limit s.stop) (p.Vbound k).1
  apply bound_seg
  intro t l u
  have x := e.rows (show t ≤ p.f by have := s.stop; omega)
  have t₀ := (p.Vbound t).1
  have v := p.Vdrop s.pos s.mid (s.small t l u)
  have m := p.V_scale s.pos s.mid
  have f := p.Fpos
  have z : p.T ≤ p.W := by have := p.coarse; have := p.gp; omega
  linarith only [v,m,mul_le_mul_of_nonneg_right p.Zbig.1 t₀,
    mul_le_mul_of_nonneg_left x f,mul_le_mul_of_nonneg_left z f,
    mul_nonneg f t₀,mul_nonneg f (show 0 ≤ p.W by have := p.wp; omega)]

theorem small_probes (e : p.Included a) :
    1000000*num (seg i j a.P) ≤ p.V k := by
  apply p.shrink (p.count_limit s.stop) (p.Vbound k).1
  apply bound_seg
  intro t _ u
  have x := e.probes (u.trans_le s.stop)
  have w : num (a.P t) ≤ 2*p.W := by have := p.coarse; omega
  have f := p.Fpos
  linarith only [p.V_scale s.pos s.mid,mul_le_mul_of_nonneg_left w f,
    mul_nonneg f (show 0 ≤ p.W by have := p.wp; omega)]

theorem small_block (e : p.Included a) :
    1000*(10*p.W+num (a.block i j).1) ≤ p.V k := by
  simp only [Groups.block,num_add]
  have w : p.W ≤ p.W^2 := by nlinarith only [p.wp]
  have := p.Vmany s.pos s.mid
  have := p.wp
  have := s.small_probes e
  have := s.small_rows e
  omega

theorem row_change :
    dy (a.before j) (p.A₀.before j) =
    dy (a.turn i) (p.A₀.turn i) + num (a.block i j).1 - num (p.A₀.block i j).1 := by
  have x := a.y_block s.order
  have y := p.A₀.y_block s.order
  rw [y_shift (a.before j) (p.A₀.before j), y_shift (a.turn i) (p.A₀.turn i)] at x
  omega

theorem from_left (e : p.Included a)
    (u : |dy (a.turn i) (p.A₀.turn i)| ≤ 10*p.W) :
    1000*|dy (a.before j) (p.A₀.before j)| ≤ p.V k := by
  have := s.small_block e
  have := s.small_block p.referenceA
  have := num_nn (a.block i j).1
  have := num_nn (p.A₀.block i j).1
  have := s.row_change (a := a)
  rw [abs_le] at u
  rcases le_total 0 (dy (a.before j) (p.A₀.before j)) with v|v
  · rw [abs_of_nonneg v]; omega
  · rw [abs_of_nonpos v]; omega

theorem from_right (e : p.Included a)
    (u : |dy (a.before j) (p.A₀.before j)| ≤ 10*p.W) :
    1000*|dy (a.turn i) (p.A₀.turn i)| ≤ p.V k := by
  have := s.small_block e
  have := s.small_block p.referenceA
  have := num_nn (a.block i j).1
  have := num_nn (p.A₀.block i j).1
  have := s.row_change (a := a)
  rw [abs_le] at u
  rcases le_total 0 (dy (a.turn i) (p.A₀.turn i)) with v|v
  · rw [abs_of_nonneg v]; omega
  · rw [abs_of_nonpos v]; omega

end Short
end BDR.Lower.Plan
