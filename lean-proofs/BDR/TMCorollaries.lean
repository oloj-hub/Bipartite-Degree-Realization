import BDR.TMDecision

/-!
# From arbitrary input lengths to bounds in the number of vertices

The separators determine the number of vertices. For inputs with every
degree below this number, the linear term can be absorbed into the
double exponential. The machine and the output bit are unchanged.
-/

namespace BDR
open Machine

/-- The input determines both the number of vertices and their degree sequence. -/
theorem degreeInput_injective :
    Function.Injective (fun x : Σ n, Fin n → ℕ => degreeInput x.2) := by
  rintro ⟨n,d⟩ ⟨m,e⟩ (h : degreeInput d = degreeInput e)
  have eq : n = m := by simpa only [del_input] using congrArg delimiters h
  subst m
  have digits := congrArg expand h
  rw [expand_input,expand_input] at digits
  have same := tab_injective digits
  have de : d = e := by
    funext i
    simpa using congrArg binary (congrFun same i)
  rw [de]

namespace Machine

private theorem envelope_mono {c b : ℕ} (r : ℕ → ℕ) (n : ℕ) (h : c ≤ b) :
    envelope c r n ≤ envelope b r n :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ h))

theorem TimeClaim.bounded {r : ℕ → ℕ} (claim : TimeClaim r)
    {c : ℕ} (le : ∀ n, n ≤ envelope c r n) (pos : ∀ n, 2 ≤ n → 0 < r n) :
    ∃ (M : Turing.TM2ComputableAux (Option Bool) Bool) (B : ℕ),
      0 < B ∧ (∀ k, Finite (M.tm.Γ k)) ∧
      ∀ (n : ℕ) (d : Fin n → ℕ), 2 ≤ n → (∀ v, d v < n) →
        ∃ b : Bool, (b = true ↔ Realizable d) ∧
          Nonempty (Turing.TM2OutputsInTime M.tm
            ((degreeInput d).map M.inputAlphabet.symm) (some [M.outputAlphabet.symm b])
            (2 ^ (2 ^ (B * r n)))) := by
  obtain ⟨M,a,_,finite,run⟩ := claim
  let z := max c a
  have p : Poly (envelope z r) id := (Poly.self _).mono
    (fun n => (le n).trans (envelope_mono _ _ (le_max_left _ _)))
  have q : Poly (envelope z r) (envelope a r) := (Poly.self _).mono
    (fun n => envelope_mono _ n (le_max_right _ _))
  obtain ⟨k,cost⟩ := ((Poly.const a).mul (p.mul (p.add (Poly.const 1)))).add q
  refine ⟨M,(z+2*k+6)*2,by positivity,finite,?_⟩
  intro n d hn hd
  obtain ⟨b,answer,⟨h⟩⟩ := run n d
  refine ⟨b,answer,⟨⟨h.toEvalsTo,h.steps_le_m.trans ?_⟩⟩⟩
  calc
    _ ≤ a * (n*(n+1)) + envelope a r n :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (input_length d hd)) _
    _ ≤ (envelope z r n + 2)^k := cost n
    _ ≤ envelope (z+2*k+6) r n := (Nat.le_succ _).trans (absorb _ _ _ _)
    _ ≤ _ := by
      rw [Nat.mul_assoc (z+2*k+6) 2 (r n)]
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (by have := pos n hn; omega)))

end Machine
end BDR
