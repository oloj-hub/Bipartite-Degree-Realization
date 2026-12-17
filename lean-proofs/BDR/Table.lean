import BDR.Tests
import BDR.Enumerate
import BDR.Soundness
import BDR.Completeness

/-! # The finite dynamic program

A layer is a finset of marked entries. It is computed once and shared by
all tests for the next layer. The enumeration uses the public path encoding.
-/
namespace BDR.Tests
variable {n k : ℕ} {α : Type} [Inhabited α] [DecidableEq α] [Fintype α]

instance (P : Tests n α) (s t : Entry n α k) (z : Grade n) (a : α) :
    Decidable (P.Update s t z a) := by
  unfold Update
  dsimp only
  infer_instance

instance (P : Tests n α) (s t : Entry n α k) : Decidable (P.Step s t) := by
  unfold Step
  infer_instance

instance (s : Entry n α k) : Decidable (Initial s) := by
  unfold Initial
  infer_instance

instance (s : Entry n α k) : Decidable (Final s) := by
  unfold Final
  infer_instance

def tabulate (P : Tests n α) (pool : Finset (Entry n α k)) :
    ℕ → Finset (Entry n α k)
  | 0 => pool.filter Initial
  | t+1 =>
    let prev := P.tabulate pool t
    pool.filter fun u => ∃ v ∈ prev, P.Step v u

def run (P : Tests n α) (k : ℕ) : Bool :=
  decide (((P.tabulate (Entry.entries n α k) (n+1)).filter Final).Nonempty)

theorem mem_tabulate (P : Tests n α) (t : ℕ) (s : Entry n α k) :
    s ∈ P.tabulate (Entry.entries n α k) t ↔ P.Marked k t s := by
  induction t generalizing s with
  | zero => simp [tabulate, Marked]
  | succ t ih => simp [tabulate, Marked, ih]

theorem run_iff (P : Tests n α) (k : ℕ) : P.run k = true ↔ P.Accept k := by
  simp [run, Accept, Finset.Nonempty, mem_tabulate]

theorem valid_of_run (P : Tests n α) (h : P.run k = true) : ∃ f, P.Valid f :=
  P.valid_of_accept ((run_iff P k).mp h)

theorem run_of_fits (P : Tests n α) (h : P.Fits k) : P.run k = true :=
  (run_iff P k).mpr (P.accept_of_fits h)

end BDR.Tests
