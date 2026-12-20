import BDR.TMWrapper

/-! # From a bounded-input program to the public machine statement -/

namespace BDR.Machine

variable {E D : Env} {n : E → ℕ} {d : ∀ i, Fin (n i) → ℕ}

/-- Access to the degree array in the branch that requires a table search. -/
structure Degrees (E : Env) {n : E → ℕ} (d : ∀ i, Fin (n i) → ℕ) : Prop where
  count : Val E n
  large : ∀ i, 2 ≤ n i
  range : ∀ i v, d i v < n i
  data : Can E (fun i => tab (fun v => num (d i v)))

theorem Degrees.pull (h : Degrees E d) (r : Into D E) :
    Degrees D (fun i => d (r i)) :=
  ⟨h.count.pull r,fun _ => h.large _,fun _ => h.range _,h.data.pull r⟩

theorem Degrees.atIndex (h : Degrees E d) {j : ∀ i, Fin (n i)}
    (v : Val E (fun i => (j i).val)) : Val E (fun i => d i (j i)) :=
  h.data.tabGet v

private theorem easy {n : ℕ} {d : Fin n → ℕ} (h : n < 2) (v : ∀ j, d j < n) :
    Realizable d := by
  refine ⟨⊥,⟨⟨fun _ => 0,fun {_ _} e => False.elim e⟩⟩,?_⟩
  intro j
  have := v j
  simp
  omega

def Searchable (W : ℕ → ℕ) : Prop :=
  ∀ {E : Env} {n : E → ℕ} {d : ∀ i, Fin (n i) → ℕ}, Degrees E d →
    (∀ i, W (n i) ≤ E.base i) → Check E (fun i => Realizable (d i))

theorem Searchable.full {W : ℕ → ℕ} (h : Searchable W) (le : ∀ n, n ≤ W n) :
    Check (inputs W le) (fun i : Input => Realizable i.d) := by
  let E := inputs W le
  have raw : Can E (fun i : Input => tab (fun v => (i.d v).bits)) :=
    (Can.arg E).congr (fun i => expand_input i.d)
  have count : Val E Input.n := by
    unfold tab at raw
    simpa only [List.length_ofFn] using raw.vecLength
  let f (i : Input) (v : Fin i.n) := min i.n (i.d v)
  have data : Can E (fun i : Input => tab (fun v => num (f i v))) := by
    apply Can.tabulate count
    intro D r j hj
    exact (((raw.pull r).tabGet hj).binaryMin (count.pull r)).congr
      (m := fun i => f (r i) (j i)) (by intro; simp [f]) |>.can
  have ok : Check E (fun i : Input => ∀ v, i.d v < i.n) := by
    apply count.allFin
    intro D r j hj
    exact (((data.pull r).tabGet hj).nat.lt (count.pull r)).iff (by intro; simp [f])
  apply ok.cases
  · intro D p valid
    have c := count.pull p
    apply ((Val.const D 2).le c).cases
    · intro F r big
      have dd : Degrees F (fun i => (p (r i)).d) :=
        ⟨c.pull r,big,fun _ => valid _,by
          apply ((data.pull p).pull r).congr
          intro i
          congr 1
          funext j
          exact congrArg num (min_eq_right (valid (r i) j).le)⟩
      exact h dd (fun i => le_rfl.trans ((p.thenDo r).base i).ge)
    · intro F r small
      exact (Check.fixed _ True).iff (fun i => iff_of_true trivial
        (easy (Nat.lt_of_not_ge (small i)) (valid _)))
  · intro D p bad
    exact (Check.fixed _ False).iff (fun i => iff_of_false id (fun h => bad i h.degree_lt))

/-- The formula in the public statements, parameterized by the root. -/
def TimeClaim (r : ℕ → ℕ) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Sym Bool) (B : ℕ),
    0 < B ∧ (∀ k, Finite (M.tm.Γ k)) ∧
    ∀ (n : ℕ) (d : Fin n → ℕ), ∃ b : Bool, (b = true ↔ Realizable d) ∧
      Nonempty (Turing.TM2OutputsInTime M.tm
        ((degreeInput d).map M.inputAlphabet.symm) (some [M.outputAlphabet.symm b])
        (B * (degreeInput d).length + 2 ^ (2 ^ (B * (r n + 1)))))

def envelope (c : ℕ) (r : ℕ → ℕ) (n : ℕ) := 2 ^ (2 ^ (c * (r n + 1)))

/-- Polynomial overhead in the whole table size is harmless. -/
theorem absorb (e c : ℕ) (r : ℕ → ℕ) (n : ℕ) :
    (envelope c r n + 2)^e + 1 ≤ envelope (c+2*e+6) r n := by
  let z := 2^(c*(r n+1))
  have big : 2 ≤ envelope c r n := Nat.le_self_pow (by positivity) _
  have a : envelope c r n + 2 ≤ envelope c r n * 2 := by omega
  let m := (z+1)*e
  have h : (envelope c r n + 2)^e ≤ 2^m := by
    unfold m
    rw [Nat.pow_mul,Nat.pow_succ]
    exact Nat.pow_le_pow_left a e
  have last : (envelope c r n + 2)^e + 1 ≤ 2^(m+1) := by
    rw [Nat.pow_succ]
    have : 0 < 2^m := by positivity
    omega
  apply last.trans
  apply Nat.pow_le_pow_right (by decide)
  have hz : 0 < z := by unfold z; positivity
  have est : m+1 ≤ z*(2*e+1) := by
    unfold m
    have := Nat.mul_le_mul_right e hz
    nlinarith
  apply est.trans
  rw [Nat.add_assoc, Nat.add_mul, Nat.pow_add]
  apply Nat.mul_le_mul_left
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
    ((by omega : 2*e+1 ≤ 2*e+6).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))

theorem toMachine {c : ℕ} {r : ℕ → ℕ} (le : ∀ n, n ≤ envelope c r n)
    (search : Searchable (envelope c r)) : TimeClaim r := by
  obtain ⟨p,e,run⟩ := Scan.main_run le (search.full le)
  refine ⟨p.machine,c+2*e+6,by omega,p.finite,?_⟩
  intro n d
  obtain ⟨b,correct,done⟩ := run n d
  refine ⟨b,correct,done.output ?_⟩
  rw [Nat.add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (absorb e c r n)

end BDR.Machine
