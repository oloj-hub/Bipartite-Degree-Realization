# Bipartite degree realization in Lean

[Theorem12.lean](Theorem12.lean) contains the decision part of Theorem 1.2.
Given `d : Fin n → ℕ`, the program `BDR.decideBDR d` returns an answer
and a work counter. The answer is true exactly when there exists a Mathlib
`SimpleGraph (Fin n)` that is bipartite and has the specified degree at
every vertex. No partition or ordering of the input is required.
Correctness covers all sizes. The numerical bound applies for `n ≥ 2`.

Run `lake build` here. The Lean toolchain and Mathlib revision are pinned.
In a fresh checkout, `lake exe cache get` fetches Mathlib's precompiled
files. After building, try the following in a Lean file in this project.

```lean
import Theorem12

#check BDR.theorem_1_2
#print axioms BDR.theorem_1_2
#eval BDR.decideBDR (fun _ : Fin 1 => 0)
```

The executable is intended for verification. Enumerating every short code
and scanning the full candidate table can exhaust memory even on small
examples. The program only receives the degree sequence. The classical
choices in the structural proof are never evaluated. Recovery is omitted.

## How the proof fits together

1. [Realization](BDR/Realization.lean) and [Necessity](BDR/Necessity.lean)
   characterize realizability by a split of equal sum with an admissible
   cutoff for each rank. The reverse implication uses
   [Hall's theorem](BDR/Hall.lean) from Mathlib to obtain the incidence
   matrix. Distinct occurrences of equal degrees remain distinct vertices.
2. [Labels](BDR/Labels.lean) records a count, an excess and one cutoff per
   grade. [Allocation](BDR/Allocation.lean) recovers the multiplicities of
   a split from adjacent labels. The algorithm checks one cutoff at each
   rank. The staircase is used to prove that a small witness exists.
3. [PublicPath](BDR/PublicPath.lean) and [Enumerate](BDR/Enumerate.lean)
   compress an entry using the retained grades and the processing bits
   on the gaps between them. [Soundness](BDR/Soundness.lean) rules out
   false positives. [Completeness](BDR/Completeness.lean) proves that
   bounded pathwidth of the witness graph suffices for acceptance.
4. [Staircase](BDR/Staircase.lean) constructs the greedy path.
   [Flanks](BDR/Flanks.lean) proves that the chosen cutoffs are antitone
   and that each nonempty fiber has a representative at a turn or endpoint.
   [Turns](BDR/Turns.lean) separates the grades at the diagonal.
5. [Rows](BDR/Rows.lean), [TimeOrder](BDR/TimeOrder.lean) and
   [Groups](BDR/Groups.lean) arrange the contacts. Either the
   [sweep](BDR/Sweep.lean) gives small pathwidth, or [Tracks](BDR/Tracks.lean)
   extracts an ordered grid with alternating contact families.
6. [OrderedGrid](BDR/OrderedGrid.lean) and [EqualSums](BDR/EqualSums.lean)
   find two collections of swaps with equal gains.
   [Exchange](BDR/Exchange.lean) and [NoGrid](BDR/NoGrid.lean) show that
   they contradict maximality of the split. [Structure](BDR/Structure.lean)
   applies this argument in both orientations.
7. [Lift](BDR/Lift.lean) contracts the copies of each grade and restores
   omitted grades. [Stretch](BDR/Stretch.lean) extends the comparison
   at a turn to its entire interval. [Certificate](BDR/Certificate.lean)
   combines these steps in `BDR.bounded_certificate`.
8. [Algorithm](BDR/Algorithm.lean) uses the resulting width bound to set
   the table capacity and proves correctness. [RunningTime](BDR/RunningTime.lean)
   derives the explicit square-root exponent from the counted computation.

## Work model

The input is an indexed sequence. [Precompute](BDR/Precompute.lean) scans
the vertices once for each grade and stores multiplicities and excesses in
a vector. [DecodeWork](BDR/DecodeWork.lean) accounts for the scans inside
the decoder, including rejected codes. [Instrument](BDR/Instrument.lean)
counts table scans, candidate updates and all ordered grade pairs inside
each update. [LocalUpdate](BDR/LocalUpdate.lean) proves the reduction to a
fixed set of tests on the two grades and the grade being introduced.

The counter uses indexed access to the input and to grade sets, ordered
grades, labels and statistics. A visit may perform a fixed number of
integer operations and such reads. The numerical bound is
`2 ^ (2 ^ (222 * Nat.sqrt (Nat.log 2 n)))`. The logarithm is binary,
and both the logarithm and square root round down.

`BDR.weighted_visit_bound` also proves the bound with coefficient
`223 + p` when every visit costs `n ^ p`. This accommodates fixed
polynomial costs for local data manipulation. Lean's finite-set
representation, allocation, the construction of enumerators, the cost of
evaluating an arbitrary input function, and bit-level or machine execution
times are outside the counter. The proof does not assert a wall-clock bound
for Lean's evaluator.
