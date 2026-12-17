import BDR.Labels

/-!
# Precomputing the data used by the local tests

One scan for each grade computes both its multiplicity and its excess.
The total degree is the excess at grade zero. The resulting array is
shared by all local comparisons, which need only its entries at the
two grades being compared and the total.
-/

namespace BDR

open Finset

variable {n : ℕ}

/-- The last field counts the input vertices inspected in this scan. -/
structure GradeStats where
  multiplicity : ℕ
  excess : ℕ
  visits : ℕ
  deriving Repr

private def visit (d : Fin n → ℕ) (grade : ℕ) (s : GradeStats) (v : Fin n) : GradeStats :=
  let x := d v
  ⟨s.multiplicity + (if x = grade then 1 else 0), s.excess + (x - grade), s.visits + 1⟩

/-- An array with one entry for each grade from 0 through n. -/
def precompute (d : Fin n → ℕ) : Vector GradeStats (n + 1) :=
  let vertices := List.finRange n
  Vector.ofFn fun i => vertices.foldl (visit d i.val) ⟨0, 0, 0⟩

private theorem scan_eq (d : Fin n → ℕ) (g : ℕ) (vs : List (Fin n)) (s : GradeStats) :
    vs.foldl (visit d g) s =
      ⟨s.multiplicity + (vs.map (fun v => if d v = g then 1 else 0)).sum,
       s.excess + (vs.map (fun v => d v - g)).sum, s.visits + vs.length⟩ := by
  induction vs generalizing s with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldl_cons, ih]
    simp [visit, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem precompute_eq (d : Fin n → ℕ) (i : Grade n) :
    (precompute d)[i.val] =
      ⟨(univ.filter (fun v => d v = i.val)).card, excess d univ i.val, n⟩ := by
  unfold precompute
  dsimp only
  rw [Vector.getElem_ofFn, scan_eq]
  simp only [Nat.zero_add, List.length_finRange, ← List.sum_toFinset _ (List.nodup_finRange n),
    List.toFinset_finRange, Finset.card_filter, excess]

/-- Local tests with no input degree function in scope. -/
private def testsFromStats (stats : Vector GradeStats (n + 1)) : Tests n (Label n) :=
  let total := stats[0].excess
  { ask := fun _ a j => decide (a.2.2 = j)
    check := fun i a j b => decide (
      (i = Fin.last n → a.1.val = 0 ∧ a.2.1.val = 0) ∧
      (i = 0 → 2 * a.2.1.val = total) ∧
      (i.val + 1 = j.val →
        b.1.val ≤ a.1.val ∧
        a.1.val ≤ b.1.val + stats[j.val].multiplicity ∧
        a.2.1.val = b.2.1.val + a.1.val) ∧
      (a.2.2 = j → 2 * (j.val * i.val + b.2.1.val + stats[i.val].excess) ≤
        total + 2 * a.2.1.val)) }

/-- Both the tests and the visit counter use the same array. -/
def prepare (d : Fin n → ℕ) : Tests n (Label n) × ℕ :=
  let stats := precompute d
  (testsFromStats stats, ∑ i : Grade n, stats[i.val].visits)

def precomputedTests (d : Fin n → ℕ) : Tests n (Label n) :=
  (prepare d).1

def precomputeVisits (d : Fin n → ℕ) : ℕ :=
  (prepare d).2

theorem precomputeVisits_eq (d : Fin n → ℕ) :
    precomputeVisits d = (n + 1) * n := by
  simp [precomputeVisits, prepare, precompute_eq, Grade]

theorem precomputedTests_eq (d : Fin n → ℕ) : precomputedTests d = tests d := by
  have total : (precompute d)[0].excess = ∑ v, d v := by
    simpa [excess] using congrArg GradeStats.excess (precompute_eq d 0)
  unfold precomputedTests prepare testsFromStats tests
  dsimp only
  congr 1
  funext i a j b
  apply decide_eq_decide.mpr
  simp only [total, precompute_eq]

theorem prepare_eq (d : Fin n → ℕ) :
    prepare d = (tests d, (n + 1) * n) :=
  Prod.ext (precomputedTests_eq d) (precomputeVisits_eq d)

end BDR
