import BDR.Lower.Composition
import BDR.TMCorollaries
import Mathlib.Tactic.Ring

/-!
# From a fast BDR machine to a fast SAT machine

We bound the length of the formula, cancel the cubic loss in the
construction, and absorb the remaining cost into the SAT bound.
-/

namespace BDR.Lower

variable {v : ℕ}

/-- A reader can check the truth condition without looking up the SAT library. -/
theorem sat_iff (F : Formula v) :
    satisfiable F ↔
      ∃ a : Fin v → Bool, ∀ C ∈ F.clauses.toList, ∃ x ∈ C, a x.1 = x.2 := by
  simp [satisfiable, Std.Sat.CNF.sat_def, Std.Sat.CNF.eval,
    Std.Sat.CNF.Clause.eval, ← Array.all_toList]

/-- The first formula is the empty conjunction. The second has an empty clause. -/
example : tokens (v := 0) ⟨#[]⟩ = [0] := by decide
example : tokens (v := 0) ⟨#[[]]⟩ = [0, 0] := by decide
example : satisfiable (v := 0) ⟨#[]⟩ := by
  rw [sat_iff]
  exact ⟨fun _ => false, by simp⟩
example : ¬ satisfiable (v := 0) ⟨#[[]]⟩ := by simp [sat_iff]

/-- With three variables, (x₀ ∨ ¬x₁) ∧ x₂ has two clause markers. -/
example : tokens (v := 3) ⟨#[[(0, true), (1, false)], [(2, true)]]⟩ =
    [3, 3, 4, 0, 7, 0] := by decide

private theorem code_pos (x : Fin v × Bool) : 0 < literalCode x := by
  unfold literalCode
  split <;> omega

private theorem code_inj : Function.Injective (@literalCode v) := by
  rintro ⟨i, b⟩ ⟨j, d⟩ h
  cases b <;> cases d <;> simp [literalCode] at h ⊢ <;> omega

private theorem split_clause (a b : List (Fin v × Bool)) (xs ys : List ℕ)
    (h : a.map literalCode ++ 0 :: xs = b.map literalCode ++ 0 :: ys) :
    a = b ∧ xs = ys := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons y _ => simp [Ne.symm (code_pos y).ne'] at h
  | cons x a ih =>
    cases b with
    | nil => simp [(code_pos x).ne'] at h
    | cons y b =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := ih b h.2
      exact ⟨by rw [code_inj h.1], rfl⟩

private theorem clauses_inj :
    Function.Injective (fun cs : List (List (Fin v × Bool)) =>
      cs.flatMap (fun C => C.map literalCode ++ [0])) := by
  intro a b h
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at h
      obtain ⟨rfl, h'⟩ := split_clause x y _ _ h
      rw [ih h']

/-- Even the declared number of variables can be recovered, including unused ones. -/
theorem cnfInput_injective :
    Function.Injective (fun z : Σ v, Formula v => cnfInput z.2) := by
  rintro ⟨v, ⟨a⟩⟩ ⟨w, ⟨b⟩⟩ h
  have e := BDR.degreeInput_injective
    (a₁ := ⟨_, (tokens (v := v) ⟨a⟩).get⟩)
    (a₂ := ⟨_, (tokens (v := w) ⟨b⟩).get⟩) h
  have eq := congrArg (fun p : Σ n, Fin n → ℕ => List.ofFn p.2) e
  simp only [List.ofFn_get, tokens, List.cons.injEq] at eq
  obtain ⟨rfl, eq⟩ := eq
  have : a = b := Array.toList_inj.mp (clauses_inj eq)
  cases this
  rfl

private theorem tokens_length (F : Formula v) (c : ℕ) (h : inFamily c F) :
    (tokens F).length ≤ 1 + v ^ c * (2 * v + 1) := by
  unfold tokens
  rw [List.length_cons, Nat.add_comm, List.flatMap_def, List.length_flatten]
  apply Nat.add_le_add_left
  apply (List.sum_le_card_nsmul _ (2 * v + 1) ?_).trans
  · simpa using Nat.mul_le_mul_right (2 * v + 1) h.2.1
  intro x hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hw
  have le := (h.2.2 C hC).length_le_card
  simp [Fintype.card_prod] at le
  simp
  omega

private theorem tokens_bounded (F : Formula v) (x : ℕ) (hx : x ∈ tokens F) : x ≤ 2 * v + 1 := by
  simp only [tokens, List.mem_cons, List.mem_flatMap, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at hx
  rcases hx with rfl | ⟨_, _, (⟨y, _, rfl⟩ | rfl)⟩
  · omega
  · unfold literalCode
    split <;> omega
  · omega

private theorem tape_length (F : Formula v) :
    (cnfInput F).length ≤ (tokens F).length * (2 * v + 2) := by
  unfold cnfInput degreeInput
  rw [List.length_flatten]
  apply (List.sum_le_card_nsmul _ (2 * v + 2) ?_).trans
  · simp
  intro x hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  have le : ((tokens F).get i).size ≤ 2 * v + 1 :=
    Nat.size_le.mpr ((tokens_bounded F _ (List.get_mem _ _)).trans_lt Nat.lt_two_pow_self)
  simpa [Nat.size_eq_bits_len] using le

/-- A deliberately coarse bound. It avoids any asymptotics on bit strings. -/
theorem polynomial_input {c : ℕ} (F : Formula v) (h : inFamily c F) :
    (cnfInput F).length + 2 ≤ v ^ (c + 8) := by
  have hv := h.1
  have h₁ : 1 ≤ v ^ c := Nat.one_le_pow c v (by omega)
  have h₂ : 2 * v + 1 ≤ 3 * v := by omega
  have h₂' : 2 * v + 2 ≤ 3 * v := by omega
  have h₃ : 1 ≤ v ^ c * v := Nat.mul_pos h₁ (by omega)
  have h₄ : 1 ≤ v ^ c * v * v := Nat.mul_pos h₃ (by omega)
  calc
    _ ≤ (1 + v ^ c * (2 * v + 1)) * (2 * v + 2) + 2 :=
      Nat.add_le_add_right ((tape_length F).trans
        (Nat.mul_le_mul_right _ (tokens_length F c h))) _
    _ ≤ (v ^ c * v + v ^ c * (3 * v)) * (3 * v) + 2 * (v ^ c * v * v) :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add h₃ (Nat.mul_le_mul_left _ h₂)) h₂')
        (by omega)
    _ = v ^ c * v ^ 2 * 14 := by ring
    _ ≤ v ^ c * v ^ 2 * v ^ 6 :=
      Nat.mul_le_mul_left _ (le_trans (by decide : 14 ≤ 2 ^ 6) (Nat.pow_le_pow_left hv 6))
    _ = v ^ (c + 8) := by rw [← pow_add, ← pow_add]

/-- Substitute the polynomial-size promise in the reduction budget. -/
theorem budget_bound {c : ℕ} (C : ℕ) (F : Formula v) (h : inFamily c F) :
    budget C (cnfInput F).length ≤ 2 ^ ((C * (2 * (c + 8)) * Nat.log 2 v) ^ 3) := by
  have hlog : 1 ≤ Nat.log 2 v := Nat.le_log_of_pow_le (by decide) h.1
  have hpow : v ≤ 2 ^ (2 * Nat.log 2 v) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) v).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hlen := (polynomial_input F h).trans (Nat.pow_le_pow_left hpow (c + 8))
  rw [← pow_mul] at hlen
  have hl := Nat.log_mono_right (b := 2) hlen
  rw [Nat.log_pow (by decide)] at hl
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply Nat.pow_le_pow_left
  exact (Nat.mul_le_mul_left C hl).trans (by apply le_of_eq; ring)

/-- The cube root cancels the cubic loss. K = 2 * D suffices. -/
theorem inner_le_sqrt {n D : ℕ} (hv : 2 ≤ v) (hD : 0 < D)
    (hn : n ≤ 2 ^ ((D * Nat.log 2 v) ^ 3)) :
    inner n (2 * D) ≤ v.sqrt := by
  have hlog := Nat.log_mono_right (b := 2) hn
  rw [Nat.log_pow (by decide)] at hlog
  let r := Nat.nthRoot 3 (Nat.log 2 n)
  have hr : r ≤ D * Nat.log 2 v := by
    by_contra! h
    exact (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)).not_ge
      ((Nat.pow_nthRoot_le (.inl (by decide))).trans hlog)
  have hq : r / (2 * D) + r / (2 * D) ≤ Nat.log 2 v := by
    apply Nat.le_of_mul_le_mul_right _ hD
    rw [← two_mul, mul_assoc, mul_comm _ D, ← mul_assoc, mul_comm (Nat.log 2 v) D,
      mul_comm (2 * D)]
    exact (Nat.div_mul_le_self r (2 * D)).trans hr
  apply Nat.le_sqrt.mpr
  unfold inner
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hq).trans
    (Nat.pow_log_le_self 2 (by omega))

/-! Both exponents on the SAT side are at most v/k up to an additive
constant. We give the elementary estimates to make the rounding explicit. -/

private theorem fourth_power {m : ℕ} (hm : 16 ≤ m) : m ^ 4 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 16 ^ 4)
    calc
      _ = ((m + 1) * 16) ^ 4 := by rw [mul_pow]
      _ ≤ (m * 17) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ = m ^ 4 * 17 ^ 4 := by rw [mul_pow]
      _ ≤ 2 ^ m * (2 * 16 ^ 4) := Nat.mul_le_mul ih (by decide)
      _ = 2 ^ (m + 1) * 16 ^ 4 := by rw [pow_succ 2 m, mul_assoc]

private theorem absorb_cube (D k : ℕ) (hk : 0 < k) :
    ∃ B : ℕ, ∀ v : ℕ, 2 ≤ v → (D * Nat.log 2 v) ^ 3 ≤ B + v / k := by
  let m₀ := 16 + D ^ 3 * k
  refine ⟨(D * m₀) ^ 3, fun v hv => ?_⟩
  let m := Nat.log 2 v
  by_cases h : m ≤ m₀
  · exact le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left D h) 3) (Nat.le_add_right _ _)
  · apply le_trans _ (Nat.le_add_left _ _)
    apply (Nat.le_div_iff_mul_le hk).mpr
    have hm : 16 + D ^ 3 * k < m := Nat.lt_of_not_ge h
    calc
      _ = m ^ 3 * (D ^ 3 * k) := by change (D * m) ^ 3 * k = _; ring
      _ ≤ m ^ 3 * m := Nat.mul_le_mul_left _ (by omega)
      _ = m ^ 4 := by rw [← pow_succ]
      _ ≤ 2 ^ m := fourth_power (by omega)
      _ ≤ v := Nat.pow_log_le_self 2 (by omega)

private theorem absorb_sqrt (k : ℕ) (hk : 0 < k) (v : ℕ) :
    v.sqrt ≤ k + v / k := by
  rcases le_total v.sqrt k with h | h
  · exact h.trans (Nat.le_add_right _ _)
  · exact le_trans ((Nat.le_div_iff_mul_le hk).mpr
      ((Nat.mul_le_mul_left _ h).trans (Nat.sqrt_le v))) (Nat.le_add_left _ _)

private theorem run_mono {M : Decider} {x : Tape} {b : Bool} {t u : ℕ}
    (h : run M x [b] t) (htu : t ≤ u) : run M x [b] u := by
  obtain ⟨p⟩ := h
  exact ⟨⟨p.toEvalsTo, p.steps_le_m.trans htu⟩⟩

/-- A sufficiently fast BDR decider yields a SAT decider at any requested
positive rate. The machines and constants are fixed before the input. -/
theorem simulate (hc : composeTM) (hr : timedReduction)
    (c k : ℕ) (hk : 0 < k) :
    ∃ K : ℕ, 0 < K ∧ (fastBDR K → fastSAT c k) := by
  obtain ⟨R, C, hR, hC, red⟩ := hr
  let D := C * (2 * (c + 8))
  have hD : 0 < D := Nat.mul_pos hC (by omega)
  obtain ⟨B, hB⟩ := absorb_cube D k hk
  refine ⟨2 * D, by omega, ?_⟩
  rintro ⟨P, A, hP, _, dec⟩
  obtain ⟨M, L, hM, hL, comp⟩ := hc R P hR hP
  refine ⟨M, L * (2 ^ B + 2 ^ B + A * 2 ^ k + 1), hM, Nat.mul_pos hL (Nat.succ_pos _), ?_⟩
  intro v F hF
  let t := budget C (cnfInput F).length
  obtain ⟨n, d, hd, iffD, hn, hy, runR⟩ := red v F
  obtain ⟨b, hb, runP⟩ := dec n d hd
  refine ⟨b, hb.trans iffD.symm, run_mono (comp _ _ _ _ _ runR runP) ?_⟩
  have ht : t ≤ 2 ^ ((D * Nat.log 2 v) ^ 3) := budget_bound C F hF
  have t₁ : t ≤ 2 ^ B * 2 ^ (v / k) := by
    rw [← pow_add]
    exact ht.trans (Nat.pow_le_pow_right (by decide) (hB v hF.1))
  have t₂ : A * 2 ^ inner n (2 * D) ≤ A * 2 ^ k * 2 ^ (v / k) := by
    rw [mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      ((inner_le_sqrt hF.1 hD (hn.trans ht)).trans (absorb_sqrt k hk v)))
  rw [mul_assoc L, add_mul, add_mul, add_mul, one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add t₁ (hy.trans t₁)) t₂)
    (Nat.one_le_pow _ _ (by decide)))

/-- Transfer the unconditional reduction to the graphical promise. -/
theorem transfer (hr : timedReduction) :
    polynomialSizeCNFETH → lowerBound := by
  rintro ⟨c, k, _, hk, hard⟩
  obtain ⟨K, hK, sim⟩ := simulate Link.composition hr c k hk
  exact ⟨K, hK, fun fast => hard (sim fast)⟩

end BDR.Lower
