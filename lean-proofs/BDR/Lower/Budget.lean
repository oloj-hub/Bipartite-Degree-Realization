import BDR.Lower.GenerateBoards

/-!
# A common size bound for the reduction

Programs in the reduction may take polynomial time in
2^((log₂(s+2))³), where s counts input symbols. The exponent is
uniform over formulas and is absorbed into C at the last step.
-/

namespace BDR.Lower
open BDR.Machine

abbrev Source := Σ v, Formula v
def tape (i : Source) := cnfInput i.2
def scale (s : ℕ) : ℕ := 2^((Nat.log 2 (s+2))^3)

theorem input_scale (s : ℕ) : s+2 ≤ 2 * scale s := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s+2)
  rw [pow_succ, mul_comm] at h
  exact h.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.le_self_pow (by decide : 3 ≠ 0) _)))

theorem scale_ge (s : ℕ) : 2 ≤ scale s := by
  have h := Nat.le_log_of_pow_le (x := 1) (by decide : 1 < 2)
    (show 2^1 ≤ s+2 by omega)
  exact (show 2 = 2^1 by rfl).trans_le (Nat.pow_le_pow_right (by decide)
    (h.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)))

theorem small_input : Poly (fun i => scale (tape i).length) (fun i => (tape i).length) :=
  ((Poly.const 2).mul (Poly.self _)).mono (fun i => by have := input_scale (tape i).length; omega)

def source : Env :=
  ⟨Source, fun i => scale (tape i).length, fun i => expand (tape i),
   ((Poly.const 2).mul small_input).mono (fun _ => expand_length _)⟩

/-- The part up to and including the circuit uses ordinary polynomial time. -/
def plain : Env :=
  ⟨Source, fun i => (tape i).length, fun i => expand (tape i),
   ((Poly.const 2).mul (Poly.self _)).mono (fun _ => expand_length _)⟩

theorem promote {x : Source → Word} (h : Can plain x) : Can source x := by
  obtain ⟨p,k,hp⟩ := h
  exact Can.of_time (p := p) ((small_input.add (Poly.const 2)).pow k) hp

theorem scale_budget (k s : ℕ) : (scale s+2)^k ≤ budget (2*k+1) s := by
  have h := scale_ge s
  have z : scale s+2 ≤ scale s ^ 2 := by nlinarith
  apply (Nat.pow_le_pow_left z k).trans
  unfold scale budget
  rw [← pow_mul, ← pow_mul, mul_pow, mul_comm _ ((Nat.log 2 (s+2)) ^ 3)]
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _))

/-- One machine writes the prescribed list for every formula. The same
constant bounds the number of entries, the word length and the time. -/
def prints (l : Source → List ℕ) : Prop :=
  ∃ (R : Transducer) (C : ℕ), finiteWork R ∧ 0 < C ∧
    ∀ i : Source,
      let t := budget C (tape i).length
      (l i).length ≤ t ∧ (degreeInput (l i).get).length ≤ t ∧
        run R (tape i) (degreeInput (l i).get) t

/-- Reading, executing the program, and writing the answer are all charged. -/
theorem print_list {l : Source → List ℕ}
    (h : Series source (fun _ => BDR.Machine.num) l)
    (ok : ∀ i j, (l i).get j < (l i).length) : prints l := by
  let y (i : Source) := degreeInput (l i).get
  obtain ⟨p,k,hp⟩ := h.bits
  have out : Small source (fun i => (y i).length) :=
    (h.length.small.mul h.length.succ.small).mono (fun i => input_length _ (ok i))
  have charge : Small source (fun i =>
      6*(tape i).length+3 + ((source.base i+2)^k + (6*(y i).length+3)) + 1) :=
    ((((Poly.const 6).mul small_input).add (Poly.const 3)).add
      ((Poly.pow_base k).add (((Poly.const 6).mul out).add (Poly.const 3)))).add (Poly.const 1)
  obtain ⟨e,he⟩ := (charge.add out).add h.length.small
  refine ⟨Emit.machine (Emit.read >>ₛ p >>ₛ Emit.write), 2*e+1, Emit.finite _, by omega, ?_⟩
  intro i t
  have bound := (he i).trans (scale_budget e (tape i).length)
  change 6*(tape i).length+3 + ((source.base i+2)^k + (6*(y i).length+3)) + 1 +
    (y i).length + (l i).length ≤ t at bound
  exact ⟨by omega, show (y i).length ≤ t by omega,
    Emit.emit (x := tape i) (y := y i) (hp i) (by omega)⟩

end BDR.Lower
