import BDR.Lower.PoolPaths

/-! # Counting all the prescribed occurrences -/
namespace BDR.Lower

def pinCount (s : Supply) (n : ℕ) := num (s.rows n).1 + num (s.cols n).1

theorem pin_count_le {s : Supply} {n : ℕ} {k : ℤ}
    (h : ∀ i < n, num (s.X i).1 + num (s.P i).1 + num (s.Y i).1 ≤ k) :
    pinCount s n ≤ n*k := by
  have e := pref_bound h
  rw [pref_plus,pref_plus] at e
  simp only [pinCount,Groups.rows,Groups.cols,Prod.fst_add,pref_fst,num_add,num_pref]
  exact e

namespace Plan
variable (p : Plan)

theorem stake_pin (i : ℕ) : num (p.stake i).1 = 1 := by
  simp [stake,fixedOne,loose]

theorem red : p.boards.p.red ≤ p.F*(2*p.P+3) := by
  have v : p.boards.p.red = pinCount p.supplyA (p.f+1) := by
    simp only [boards,Pool.red,poolOf,pinCount,reflect,num_rev]
  rw [v,show p.F = ((p.f+1:ℕ):ℤ) by simp [F]]
  apply pin_count_le
  intro i hi
  have a := p.aReg (Nat.le_of_lt_succ hi)
  have l := a.xPins
  have r := a.yPins
  dsimp only at l r
  simp only [supplyA,shiftStock,Prod.fst_add,num_shift,p.frame.pinsX,p.frame.pinsY,
    add_zero]
  split
  · rw [stake_pin]; omega
  · rw [Prod.fst_zero,num_zero]; omega

theorem blue : p.boards.p.blue ≤ p.F*(2*p.P+3) := by
  have v : p.boards.p.blue = pinCount p.supplyB (p.f+1) := by
    simp only [boards,Pool.blue,poolOf,pinCount,reflect,num_rev]
  rw [v,show p.F = ((p.f+1:ℕ):ℤ) by simp [F]]
  apply pin_count_le
  intro i hi
  have a : 0 < i → num (p.BX i).1 ≤ p.P := by
    intro e
    have w := (p.bReg (show i-1 < p.f by omega)).yPins
    rw [Nat.sub_add_cancel e] at w
    exact w
  have b : i < p.f → num (p.BY i).1 ≤ p.P := fun e => (p.bReg e).xPins
  have c := p.chain.cost
  simp only [supplyB,Prod.fst_add,add_zero]
  split_ifs <;>
    simp only [stake_pin,shiftStock,num_shift,p.frame.pinsX,p.frame.pinsY,
      Prod.fst_zero,num_zero] <;> omega

theorem pin_budget : p.boards.p.charge+1 < p.g := by
  have h := p.chain.cost
  have u := p.Fbig
  have a : p.boards.p.red+1 ≤ 10*p.F*(p.P+10) := by
    linarith only [p.red,u,mul_nonneg p.Fpos h]
  have b : p.boards.p.blue+1 ≤ 10*p.F*(p.P+10) := by
    linarith only [p.blue,u,mul_nonneg p.Fpos h]
  have t := p.boards.p.red_nn
  have v := p.boards.p.blue_nn
  have w := mul_le_mul a b (by omega) (by omega)
  apply lt_of_le_of_lt _ p.room
  unfold Pool.charge Pool.key
  rw [sq]
  change _ ≤ 10*p.F*(p.P+10)*(10*p.F*(p.P+10))
  linarith only [w]

end Plan
end BDR.Lower
