import BDR.TMDegreeStats
import BDR.TableBound

/-! # Computing the square-root capacity -/

namespace BDR.Machine

variable {E : Env} {n : E → ℕ}

theorem Val.sqrt (v : Val E n) : Val E (fun i => Nat.sqrt (n i)) := by
  refine Val.cutoff v (fun _ => Nat.sqrt_le_self _) ?_
  intro D r t vt _
  exact ((vt.succ.pow 2).le (v.pull r)).iff (fun _ => Nat.le_sqrt'.symm)

private theorem pow_scale (n : ℕ) : 2 ^ scale n ≤ (n+1)*2 := by
  unfold scale
  rw [Nat.pow_succ]
  apply Nat.mul_le_mul_right
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sqrt_le_self _)).trans
  by_cases hn : n = 0
  · simp [hn]
  · exact (Nat.pow_log_le_self _ hn).trans (Nat.le_succ _)

private theorem pow_depth (n : ℕ) : 2 ^ BDR.D n ≤ ((n+1)*2)^2 * 2 := by
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) (D_le n)).trans
  rw [Nat.pow_succ,Nat.mul_comm 2 (scale n),Nat.pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (pow_scale n) _)

theorem Val.gradeCapacity (v : Val E n) : Val E (fun i => capacity (n i)) := by
  have two := Val.const E 2
  have t := (v.pow 2).pred
  have k : Val E (fun i => K (n i)) :=
    two.powVar t.log.sqrt.succ (fun _ => by decide)
      ((t.succ.small.mul two.small).mono (fun _ => pow_scale _))
  have depth := ((v.pow 2).logBase k (fun _ => K_ge_two _)).succ
  have len := two.powVar depth (fun _ => by decide)
    ((((v.succ.small.mul two.small).pow 2).mul two.small).mono (fun _ => pow_depth _))
  have l := ((Val.const E 9).mul len).sub (Val.const E 8)
  have height := (two.mul depth).add (Val.const E 4)
  have j := (((Val.const E 4).mul k).mul height).mul (v.log.succ.pow 2)
  have tks := (Val.const E 6).add (j.mul l.succ)
  have w := (((Val.const E 100).mul height).mul (tks.add two)).succ
  exact v.min (two.mul w.succ).pred

end BDR.Machine
