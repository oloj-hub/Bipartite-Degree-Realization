import BDR.Lower.GenerateWalk

/-!
# From a formula to equally many comparisons and step times

Both f and p are the same power of two. The input length bounds this
power polynomially. The depth of either subdivision is logarithmic.
-/
namespace BDR.Lower
open BDR.Machine

def raw (i : Source) := 3*registers i + (instructions i).length + 8
def depth (i : Source) := Nat.log 2 (raw i) + 3
def blocks (i : Source) := 2^(Nat.log 2 (raw i)+1)
def problem (i : Source) := Ticks.build (4*blocks i) (blocks i) (instructions i)

theorem depth_pos (i : Source) : 3 ≤ depth i := by unfold depth; omega

theorem problem_size (i : Source) :
    (problem i).f = 2^depth i ∧ (problem i).p = 2^depth i := by
  have e : 4*blocks i = 2^depth i := by
    unfold blocks depth
    rw [show Nat.log 2 (raw i)+3 = (Nat.log 2 (raw i)+1)+2 by omega,pow_add _ _ 2,mul_comm]
    rfl
  exact ⟨e,e⟩

theorem raw_lt (i : Source) : raw i < blocks i :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) (raw i)

theorem problem_valid (i : Source) : (problem i).Valid := by
  have := raw_lt i
  exact Ticks.valid (by omega) (by omega)

theorem problem_iff (i : Source) : (problem i).Possible ↔ satisfiable i.2 := by
  have h := raw_lt i
  unfold raw at h
  have b : (instructions i).length+2 ≤ blocks i := by omega
  have r : InRange (constraintList i) (registers i) := numbered_bound _
  exact (Iff.intro (Ticks.backward b (circuit_bound r (by omega))) (Ticks.forward b)).trans
    (circuit_sat i)

theorem raw_val : Val plain raw :=
  (((Val.const plain 3).mul constraints.1).add build_circuit.length).add (Val.const plain 8)

theorem blocks_val : Val plain blocks := by
  apply (Val.const plain 2).powVar raw_val.log.succ (fun _ => by decide)
  apply (raw_val.small.mul (Poly.const 2)).mono
  intro i
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by unfold raw; omega))

theorem depth_val : Val source depth :=
  promote (raw_val.log.add (Val.const plain 3)).can

theorem problem_gen : GenWalk source problem := by
  have h : Script source instructions := promote build_circuit.can
  have u : Val source blocks := promote blocks_val.can
  exact Ticks.gen h ((Val.const _ 4).mul u) u

theorem base_size : Small plain (fun i => 2^depth i) :=
  ((Val.const plain 4).mul blocks_val).small.mono (fun i => (problem_size i).1.ge)

end BDR.Lower
