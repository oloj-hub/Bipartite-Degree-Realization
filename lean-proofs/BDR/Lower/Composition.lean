/-
Copyright (c) 2018, 2025 Mario Carneiro. All rights reserved.
Copyright (c) 2020 Pim Spelier, Daan van Gent. All rights reserved.
Released under Apache 2.0 license as described in LICENSE-Mathlib.
Adapted from vincentqb's mathlib4 PR #44441, commit
9b5223d224de9a3f70abf925f5b9a16fad6a03ac, files StateTransition,
StackTuringMachine and Computable. Changes include namespacing, backporting
the simulation proofs to v4.32.0-rc1 and proving the finite-alphabet bound.
-/
import BDR.Lower.Statement

/-!
# Composition of finite TM2 machines

The first machine leaves exactly one stack populated. Two transfers, each
reversing the word, place that stack in the second machine's input order.
Each transfer uses two steps per letter and one final test.
-/

open Turing StateTransition

namespace BDR.Lower.Link
/-- Induction along a run `h` from `a` to `b`: if `motive 0 a` holds and every step `f c = some c'`
takes `motive n c` to `motive (n + 1) c'`, then `motive h.steps b` holds. -/
theorem run_induction {σ : Type*} {f : σ → Option σ} {a b : σ} (h : EvalsTo f a (some b))
    (motive : ℕ → σ → Prop) (zero : motive 0 a)
    (succ : ∀ n c c', motive n c → f c = some c' → motive (n + 1) c') : motive h.steps b := by
  suffices ∀ n c, (flip bind f)^[n] (some a) = some c → motive n c from this _ _ h.evals_in_steps
  intro n
  induction n with
  | zero => rintro c ⟨⟩; exact zero
  | succ n ih =>
    intro c' hc'
    rw [Function.iterate_succ_apply'] at hc'
    obtain ⟨c, hc, hc'⟩ := Option.bind_eq_some_iff.1 hc'
    exact succ n c c' (ih c hc) hc'

/-- A map sending every step of `f` to a step of `g` sends a run of `f` to a run of `g` with the
same number of steps. -/
def mapRun {σ τ : Type*} {f : σ → Option σ} {g : τ → Option τ} (tr : σ → τ)
    (htr : ∀ c c', f c = some c' → g (tr c) = some (tr c')) {a b : σ} (h : EvalsTo f a (some b)) :
    EvalsTo g (tr a) (some (tr b)) where
  steps := h.steps
  evals_in_steps := run_induction h (fun n c ↦ (flip bind g)^[n] (some (tr a)) = some (tr c)) rfl
    fun n c c' ih hc ↦ by rw [Function.iterate_succ_apply', ih]; exact htr c c' hc

section
open Function Turing.TM2 Turing.TM2.Stmt
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- A transfer loop between distinct stacks `k₁` and `k₂`: the label `L` pops `k₁` into the state,
from which `rd` reads the popped letter translated by `get`; if there was none, it jumps to `L'`,
otherwise to `P x`, which pushes `x` onto `k₂` and jumps back to `L`. Started at `L`, the machine
reaches `L'` in `2 * (S k₁).length + 1` steps, with `k₁` empty and `S k₁`, translated by `get`,
pushed onto `k₂` in reverse order. -/
theorem iterate_transfer (M : Λ → Stmt Γ Λ σ) {k₁ k₂ : K} (hk : k₁ ≠ k₂) {get : Γ k₁ → Γ k₂}
    {rd : σ → Option (Γ k₂)} {w : σ → Option (Γ k₁) → σ} {L L' : Λ} {P : Γ k₂ → Λ}
    (hL : M L = pop k₁ w (goto fun s ↦ (rd s).elim L' P))
    (hP : ∀ x, M (P x) = push k₂ (fun _ ↦ x) (goto fun _ ↦ L))
    (hrd : ∀ s o, rd (w s o) = o.map get) (hw : ∀ s o o', w (w s o) o' = w s o')
    (S : ∀ k, List (Γ k)) (s : σ) :
    (flip bind (step M))^[2 * (S k₁).length + 1] (some ⟨some L, s, S⟩) =
      some ⟨some L', w s none, update (update S k₁ []) k₂ (((S k₁).map get).reverse ++ S k₂)⟩ := by
  generalize hl : S k₁ = l
  induction l generalizing S s with
  | nil =>
    have hS : update S k₁ [] = S := Function.update_eq_self_iff.2 hl.symm
    simp [flip, step, stepAux, hL, hl, hrd, hS]
  | cons x l ih =>
    have h₂ : (flip bind (step M))^[2] (some ⟨some L, s, S⟩) =
        some ⟨some L, w s (some x), update (update S k₁ l) k₂ (get x :: S k₂)⟩ := by
      simp [flip, step, stepAux, hL, hP, hl, hrd, Function.update_of_ne hk.symm]
    rw [show 2 * (x :: l).length + 1 = 2 * l.length + 1 + 2 by rw [List.length_cons]; omega,
      Function.iterate_add_apply, h₂, ih _ _ (by simp [Function.update_of_ne hk])]
    simp [hw, Function.update_comm hk.symm]

end

namespace TM2Compose

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (tm₁ tm₂ : FinTM2)

/-- Stacks of the composed machine: those of both machines and one more. -/
abbrev K' : Type := tm₁.K ⊕ tm₂.K ⊕ Unit

/-- Letters of the stacks of the composed machine; the extra stack holds input letters of
`tm₂`. -/
abbrev Γ' : K' tm₁ tm₂ → Type
  | .inl k => tm₁.Γ k
  | .inr (.inl k) => tm₂.Γ k
  | .inr (.inr _) => tm₂.Γ tm₂.k₀

/-- Labels of the composed machine: those of both machines and, for each transfer `b : Bool`
(`false`: from the output stack of `tm₁` to the extra stack; `true`: from the extra stack to the
input stack of `tm₂`), a loop label `(b, none)` that pops a letter and a label `(b, some x)` that
pushes the letter `x`. -/
abbrev Λ' : Type := tm₁.Λ ⊕ tm₂.Λ ⊕ Bool × Option (tm₂.Γ tm₂.k₀)

/-- States of the composed machine: those of both machines and a one-letter buffer. -/
abbrev σ' : Type := tm₁.σ × tm₂.σ × Option (tm₂.Γ tm₂.k₀)

variable {tm₁ tm₂}

/-- Stacks of the composed machine from stacks of both machines and the extra stack. -/
@[simp]
def combine (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k)) (t : List (tm₂.Γ tm₂.k₀)) :
    ∀ k, List (Γ' tm₁ tm₂ k)
  | .inl k => S₁ k
  | .inr (.inl k) => S₂ k
  | .inr (.inr _) => t

@[simp]
theorem update_combine_inl (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (t : List (tm₂.Γ tm₂.k₀)) (k : tm₁.K) (x : List (tm₁.Γ k)) :
    Function.update (combine S₁ S₂ t) (.inl k) x = combine (Function.update S₁ k x) S₂ t := by
  funext k'; rcases k' with k' | k' | _ <;> simp [Function.update_of_ne]

@[simp]
theorem update_combine_inr_inl (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (t : List (tm₂.Γ tm₂.k₀)) (k : tm₂.K) (x : List (tm₂.Γ k)) :
    Function.update (combine S₁ S₂ t) (.inr (.inl k)) x =
      combine S₁ (Function.update S₂ k x) t := by
  funext k'; rcases k' with k' | k' | _ <;> simp [Function.update_of_ne]

@[simp]
theorem update_combine_inr_inr (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (t x : List (tm₂.Γ tm₂.k₀)) :
    Function.update (combine S₁ S₂ t) (.inr (.inr ())) x = combine S₁ S₂ x := by
  funext k'; rcases k' with k' | k' | _ <;> simp [Function.update_of_ne]

/-- A statement of `tm₁` as one of the composed machine; `halt` starts the first transfer. -/
def trStmt₁ : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ → TM2.Stmt (Γ' tm₁ tm₂) (Λ' tm₁ tm₂) (σ' tm₁ tm₂)
  | .push k f q => .push (.inl k) (fun s ↦ f s.1) (trStmt₁ q)
  | .peek k f q => .peek (.inl k) (fun s o ↦ (f s.1 o, s.2)) (trStmt₁ q)
  | .pop k f q => .pop (.inl k) (fun s o ↦ (f s.1 o, s.2)) (trStmt₁ q)
  | .load f q => .load (fun s ↦ (f s.1, s.2)) (trStmt₁ q)
  | .branch f q₁ q₂ => .branch (fun s ↦ f s.1) (trStmt₁ q₁) (trStmt₁ q₂)
  | .goto f => .goto fun s ↦ .inl (f s.1)
  | .halt => .goto fun _ ↦ .inr (.inr (false, none))

/-- A statement of `tm₂` as one of the composed machine. -/
def trStmt₂ : TM2.Stmt tm₂.Γ tm₂.Λ tm₂.σ → TM2.Stmt (Γ' tm₁ tm₂) (Λ' tm₁ tm₂) (σ' tm₁ tm₂)
  | .push k f q => .push (.inr (.inl k)) (fun s ↦ f s.2.1) (trStmt₂ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o ↦ (s.1, f s.2.1 o, s.2.2)) (trStmt₂ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o ↦ (s.1, f s.2.1 o, s.2.2)) (trStmt₂ q)
  | .load f q => .load (fun s ↦ (s.1, f s.2.1, s.2.2)) (trStmt₂ q)
  | .branch f q₁ q₂ => .branch (fun s ↦ f s.2.1) (trStmt₂ q₁) (trStmt₂ q₂)
  | .goto f => .goto fun s ↦ .inr (.inl (f s.2.1))
  | .halt => .halt

/-- A configuration of `tm₁` as one of the composed machine, given the state `w` of `tm₂` with
the buffer, the stacks `S₂` of `tm₂` and the extra stack `t`; a halted configuration is sent to
the loop label of the first transfer. -/
def trCfg₁ (w : tm₂.σ × Option (tm₂.Γ tm₂.k₀)) (S₂ : ∀ k, List (tm₂.Γ k))
    (t : List (tm₂.Γ tm₂.k₀)) (c : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ) :
    TM2.Cfg (Γ' tm₁ tm₂) (Λ' tm₁ tm₂) (σ' tm₁ tm₂) :=
  ⟨some (c.l.elim (.inr (.inr (false, none))) .inl), (c.var, w), combine c.stk S₂ t⟩

/-- A configuration of `tm₂` as one of the composed machine, given the state `v₁` of `tm₁`, the
buffer `r`, the stacks `S₁` of `tm₁` and the extra stack `t`. -/
def trCfg₂ (v₁ : tm₁.σ) (r : Option (tm₂.Γ tm₂.k₀)) (S₁ : ∀ k, List (tm₁.Γ k))
    (t : List (tm₂.Γ tm₂.k₀)) (c : TM2.Cfg tm₂.Γ tm₂.Λ tm₂.σ) :
    TM2.Cfg (Γ' tm₁ tm₂) (Λ' tm₁ tm₂) (σ' tm₁ tm₂) :=
  ⟨c.l.map fun l ↦ .inr (.inl l), (v₁, c.var, r), combine S₁ c.stk t⟩

theorem stepAux_trStmt₁ (q : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ) (v : tm₁.σ)
    (w : tm₂.σ × Option (tm₂.Γ tm₂.k₀)) (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (t : List (tm₂.Γ tm₂.k₀)) :
    TM2.stepAux (trStmt₁ q) (v, w) (combine S₁ S₂ t) = trCfg₁ w S₂ t (TM2.stepAux q v S₁) := by
  induction q generalizing v S₁ with
  | branch f q₁ q₂ ih₁ ih₂ => cases he : f v <;> simp [trStmt₁, TM2.stepAux, he, ih₁, ih₂]
  | _ => simp_all [TM2.stepAux, trStmt₁, trCfg₁]

theorem stepAux_trStmt₂ (q : TM2.Stmt tm₂.Γ tm₂.Λ tm₂.σ) (v₁ : tm₁.σ) (v : tm₂.σ)
    (r : Option (tm₂.Γ tm₂.k₀)) (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (t : List (tm₂.Γ tm₂.k₀)) :
    TM2.stepAux (trStmt₂ q) (v₁, v, r) (combine S₁ S₂ t) =
      trCfg₂ v₁ r S₁ t (TM2.stepAux q v S₂) := by
  induction q generalizing v S₂ with
  | branch f q₁ q₂ ih₁ ih₂ => cases he : f v <;> simp [trStmt₂, TM2.stepAux, he, ih₁, ih₂]
  | _ => simp_all [TM2.stepAux, trStmt₂, trCfg₂]

variable (e : tm₁.Γ tm₁.k₁ → tm₂.Γ tm₂.k₀)

/-- The program of the composed machine; the transfer labels are described in the section
comment. -/
def tr : Λ' tm₁ tm₂ → TM2.Stmt (Γ' tm₁ tm₂) (Λ' tm₁ tm₂) (σ' tm₁ tm₂)
  | .inl l => trStmt₁ (tm₁.m l)
  | .inr (.inl l) => trStmt₂ (tm₂.m l)
  | .inr (.inr (false, none)) =>
      .pop (.inl tm₁.k₁) (fun s o ↦ (s.1, s.2.1, o.map e))
        (.goto fun s ↦ s.2.2.elim (.inr (.inr (true, none))) fun x ↦ .inr (.inr (false, some x)))
  | .inr (.inr (false, some x)) =>
      .push (.inr (.inr ())) (fun _ ↦ x) (.goto fun _ ↦ .inr (.inr (false, none)))
  | .inr (.inr (true, none)) =>
      .pop (.inr (.inr ())) (fun s o ↦ (s.1, s.2.1, o))
        (.goto fun s ↦ s.2.2.elim (.inr (.inl tm₂.main)) fun x ↦ .inr (.inr (true, some x)))
  | .inr (.inr (true, some x)) =>
      .push (.inr (.inl tm₂.k₀)) (fun _ ↦ x) (.goto fun _ ↦ .inr (.inr (true, none)))

/-- The composed machine: it runs `tm₁`, moves its output onto the input stack of `tm₂`,
translating letters by `e`, and runs `tm₂`. It is reducible, like `K'`, `Γ'`, `Λ'` and `σ'`, so
that its finiteness instances are inferred from those of `tm₁` and `tm₂`, and its fields unfold
in the proofs below. -/
abbrev machine : FinTM2 where
  K := K' tm₁ tm₂
  k₀ := .inl tm₁.k₀
  k₁ := .inr (.inl tm₂.k₁)
  Γ := Γ' tm₁ tm₂
  Λ := Λ' tm₁ tm₂
  main := .inl tm₁.main
  σ := σ' tm₁ tm₂
  initialState := (tm₁.initialState, tm₂.initialState, none)
  m := tr e

/-- A step of `tm₁` is a step of the composed machine. -/
theorem step_trCfg₁ (w : tm₂.σ × Option (tm₂.Γ tm₂.k₀)) (S₂ : ∀ k, List (tm₂.Γ k))
    (t : List (tm₂.Γ tm₂.k₀)) (c c' : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ) (h : TM2.step tm₁.m c = some c') :
    (machine e).step (trCfg₁ w S₂ t c) = some (trCfg₁ w S₂ t c') := by
  obtain ⟨_ | l, v, S⟩ := c <;> cases h
  exact congrArg some (stepAux_trStmt₁ (tm₁.m l) v w S S₂ t)

/-- A step of `tm₂` is a step of the composed machine. -/
theorem step_trCfg₂ (v₁ : tm₁.σ) (r : Option (tm₂.Γ tm₂.k₀)) (S₁ : ∀ k, List (tm₁.Γ k))
    (t : List (tm₂.Γ tm₂.k₀)) (c c' : TM2.Cfg tm₂.Γ tm₂.Λ tm₂.σ) (h : TM2.step tm₂.m c = some c') :
    (machine e).step (trCfg₂ v₁ r S₁ t c) = some (trCfg₂ v₁ r S₁ t c') := by
  obtain ⟨_ | l, v, S⟩ := c <;> cases h
  exact congrArg some (stepAux_trStmt₂ (tm₂.m l) v₁ v r S₁ S t)

/-- The initial configuration of the composed machine is that of `tm₁`, translated. -/
theorem initList_machine (l : List (tm₁.Γ tm₁.k₀)) :
    initList (machine e) l = trCfg₁ (tm₂.initialState, none) (fun _ ↦ []) [] (initList tm₁ l) := by
  simp only [initList, trCfg₁]
  congr 1
  funext k; rcases k with k | k | _ <;> simp

/-- The halting configuration of the composed machine is that of `tm₂`, translated. -/
theorem haltList_machine (l : List (tm₂.Γ tm₂.k₁)) :
    haltList (machine e) l = trCfg₂ tm₁.initialState none (fun _ ↦ []) [] (haltList tm₂ l) := by
  simp only [haltList, trCfg₂]
  congr 1
  funext k; rcases k with k | k | _ <;> simp

private theorem haltEq (tm : FinTM2) (l : List (tm.Γ tm.k₁)) :
    haltList tm l = (⟨none, tm.initialState,
      Function.update (fun _ ↦ []) tm.k₁ l⟩ : TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  unfold haltList
  congr 1
  funext i
  by_cases h : i = tm.k₁
  · subst i; simp
  · simp [h]

private theorem initEq (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    initList tm l = (⟨some tm.main, tm.initialState,
      Function.update (fun _ ↦ []) tm.k₀ l⟩ : TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  unfold initList
  congr 1
  funext i
  by_cases h : i = tm.k₀
  · subst i; simp
  · simp [h]

/-- The two transfers lead from the halting configuration of `tm₁` with output `y` to the initial
configuration of `tm₂` with input `y.map e`, in `4 * y.length + 2` steps. -/
def transfers (y : List (tm₁.Γ tm₁.k₁)) :
    EvalsTo (machine e).step (trCfg₁ (tm₂.initialState, none) (fun _ ↦ []) [] (haltList tm₁ y))
      (some (trCfg₂ tm₁.initialState none (fun _ ↦ []) [] (initList tm₂ (y.map e)))) where
  steps := 4 * y.length + 2
  evals_in_steps := by
    have h₁ : (flip bind (TM2.step (tr e)))^[2 * y.length + 1]
        (some (trCfg₁ (tm₂.initialState, none) (fun _ ↦ []) [] (haltList tm₁ y))) =
        some ⟨some (.inr (.inr (true, none))), (tm₁.initialState, tm₂.initialState, none),
          combine (fun _ ↦ []) (fun _ ↦ []) (y.map e).reverse⟩ := by
      simpa [trCfg₁, haltEq] using iterate_transfer (tr e) (k₁ := .inl tm₁.k₁)
        (k₂ := .inr (.inr ())) (get := e) (rd := (·.2.2)) (w := fun s o ↦ (s.1, s.2.1, o.map e))
        (L := .inr (.inr (false, none))) (L' := .inr (.inr (true, none)))
        (P := fun x ↦ .inr (.inr (false, some x))) (by simp) rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ _ ↦ rfl) (combine (Function.update (fun _ ↦ []) tm₁.k₁ y) (fun _ ↦ []) [])
        (tm₁.initialState, tm₂.initialState, none)
    have h₂ : (flip bind (TM2.step (tr e)))^[2 * y.length + 1]
        (some ⟨some (.inr (.inr (true, none))), (tm₁.initialState, tm₂.initialState, none),
          combine (fun _ ↦ []) (fun _ ↦ []) (y.map e).reverse⟩) =
        some (trCfg₂ tm₁.initialState none (fun _ ↦ []) [] (initList tm₂ (y.map e))) := by
      simpa [trCfg₂, initEq] using iterate_transfer (tr e) (k₁ := .inr (.inr ()))
        (k₂ := .inr (.inl tm₂.k₀)) (get := id) (rd := (·.2.2)) (w := fun s o ↦ (s.1, s.2.1, o))
        (L := .inr (.inr (true, none))) (L' := .inr (.inl tm₂.main))
        (P := fun x ↦ .inr (.inr (true, some x))) (by simp) rfl (fun _ ↦ rfl) (fun _ _ ↦ by simp)
        (fun _ _ _ ↦ rfl) (combine (fun _ ↦ []) (fun _ ↦ []) (y.map e).reverse)
        (tm₁.initialState, tm₂.initialState, none)
    rw [show 4 * y.length + 2 = 2 * y.length + 1 + (2 * y.length + 1) by omega,
      Function.iterate_add_apply]
    exact (congrArg (flip bind (machine e).step)^[2 * y.length + 1] h₁).trans h₂

end TM2Compose

open TM2Compose in
/-- A run of `tm₂` from `y.map e` to `z` after a run of `tm₁` from `l` to `y` gives a run of the
composed machine `TM2Compose.machine e` from `l` to `z`, which takes `4 * y.length + 2` more
steps. -/
def chain {tm₁ tm₂ : FinTM2} (e : tm₁.Γ tm₁.k₁ → tm₂.Γ tm₂.k₀) {l : List (tm₁.Γ tm₁.k₀)}
    {y : List (tm₁.Γ tm₁.k₁)} {l₂ : List (tm₂.Γ tm₂.k₀)} {z : List (tm₂.Γ tm₂.k₁)}
    (h₂ : TM2Outputs tm₂ l₂ (some z)) (hy : y.map e = l₂) (h₁ : TM2Outputs tm₁ l (some y)) :
    TM2Outputs (machine e) l (some z) where
  steps := h₂.steps + (4 * y.length + 2 + h₁.steps)
  evals_in_steps := by
    subst hy
    rw [initList_machine, Option.map_some _ (haltList (machine e)), haltList_machine]
    exact (((mapRun _ (step_trCfg₁ e _ _ _) h₁).trans _ _ _ _ (transfers e y)).trans _ _ _ _
      (mapRun _ (step_trCfg₂ e _ _ _ _) h₂)).evals_in_steps

@[simp]
theorem chain_steps {tm₁ tm₂ : FinTM2} (e : tm₁.Γ tm₁.k₁ → tm₂.Γ tm₂.k₀)
    {l : List (tm₁.Γ tm₁.k₀)} {y : List (tm₁.Γ tm₁.k₁)} {l₂ : List (tm₂.Γ tm₂.k₀)}
    {z : List (tm₂.Γ tm₂.k₁)} (h₂ : TM2Outputs tm₂ l₂ (some z)) (hy : y.map e = l₂)
    (h₁ : TM2Outputs tm₁ l (some y)) :
    (chain e h₂ hy h₁).steps = h₂.steps + (4 * y.length + 2 + h₁.steps) :=
  rfl


/-- The composition preserves finiteness even for the auxiliary stacks. -/
theorem composition : composeTM := by
  intro R D hR hD
  let e := D.inputAlphabet.symm ∘ R.outputAlphabet
  let M : Decider := ⟨TM2Compose.machine e, R.inputAlphabet, D.outputAlphabet⟩
  refine ⟨M, 4, ?_, by decide, ?_⟩
  · rintro (j | j | u)
    · exact hR j
    · exact hD j
    · exact hD D.tm.k₀
  rintro x y b t u ⟨p⟩ ⟨q⟩
  have hy : (y.map R.outputAlphabet.symm).map e = y.map D.inputAlphabet.symm := by
    simp [List.map_map, Function.comp_def, e]
  refine ⟨⟨chain e q.toEvalsTo hy p.toEvalsTo, ?_⟩⟩
  rw [chain_steps, List.length_map]
  have := p.steps_le_m
  have := q.steps_le_m
  omega

end BDR.Lower.Link
