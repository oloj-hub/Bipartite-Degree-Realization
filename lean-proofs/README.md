# Bipartite degree realization in Lean

Given $n$ nonnegative integers, can we assign them as the degrees of
the $n$ vertices of a simple bipartite graph? The bipartition is unknown.
Lean proves that two deterministic machines decide this problem within
the respective time bounds of Theorems 1 and 1a. Both proofs count
transitions of Mathlib's **TM2** stack machine.

## Results

For the input range in the paper, start with the following two theorems.
Their statements spell out the graph, the output and the time bound.
Write $L=\lfloor\log_2 n\rfloor$. Each row gives one machine and one
positive integer $B$ that work for every $n\ge 2$ and every degree
sequence with all entries below $n$.

| Decision result | Lean theorem | Upper bound on TM2 steps |
| --- | --- | --- |
| [Theorem 1](Theorem1.lean) | `BDR.theorem_1_bounded` | $2^{2^{B\lfloor\sqrt{L}\rfloor}}$ |
| [Theorem 1a](Theorem1a.lean) | `BDR.theorem_1a_bounded` | $2^{2^{B\lfloor\sqrt[3]{L}\rfloor}}$ |

Each machine halts with one bit. It returns `true` if and only if there is
a simple bipartite graph on `Fin n` in which vertex $v$ has degree $d(v)$
for every $v$. Both results are unconditional. The proofs establish the
existence of the machines. This project covers decision only and
provides no executable solver or graph reconstruction routine.

### Arbitrary nonnegative degrees

An out-of-range degree can have arbitrarily many digits even for fixed
$n$. The general statements allow time to read the input word $x$.
They also cover $n=0$ and $n=1$.

| Lean theorem | Statement in [TMStatement](BDR/TMStatement.lean) | Value of $r$ |
| --- | --- | --- |
| `BDR.theorem_1_tm` | `BDR.Decision1TM` | $\lfloor\sqrt{L}\rfloor$ |
| `BDR.theorem_1a_tm` | `BDR.Decision1aTM` | $\lfloor\sqrt[3]{L}\rfloor$ |

Each theorem bounds the number of steps by

$$
B\,|x|+2^{2^{B(r+1)}}.
$$

Here Lean uses `Nat.log 2 n`, which is zero for $n=0$. The original
names `BDR.theorem_1_decision` and `BDR.theorem_1a_decision` now refer
to the corresponding machine statements. [TMCorollaries](BDR/TMCorollaries.lean)
derives the bounds in the first table for the same machines by enlarging
the constant.

## What to check by hand

For the decision bounds, the only project-specific definition in the
two `_bounded` statements is `BDR.degreeInput`. For the general results,
read the two propositions alongside it in [TMStatement](BDR/TMStatement.lean).
This file imports only Mathlib. The following checks connect these
statements to the paper.

1. **Input.** `degreeInput` lists degrees in vertex order, with the least
   significant bit first. A digit is `some false` or `some true`.
   Each degree ends with `none`, including zero, which has no digits.
   For example, $(2,0,1)$ gives `[some false, some true, none, none, some true, none]`.
   [`degreeInput_injective`](BDR/TMCorollaries.lean) proves that the word
   determines both $n$ and $d$. The statements concern these encoded
   sequences and impose no requirement on malformed words.
2. **Decision.** Read both directions of the equivalence for `b = true`.
   In `SimpleGraph (Fin n)` the expression `(G.neighborSet v).ncard` counts
   the neighbors of $v$. The graph must satisfy `G.IsBipartite`. The
   input need not be sorted and supplies no bipartition.
3. **Uniformity and finiteness.** The machine and $B$ precede the input
   quantifiers. Mathlib's [`FinTM2`](https://github.com/leanprover-community/mathlib4/blob/360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56/Mathlib/Computability/TuringMachine/Computable.lean#L46-L72)
   makes the sets of stacks, labels and internal states finite. The extra clause `∀ k, Finite (M.tm.Γ k)`
   makes every work alphabet finite as well. The [input and output equivalences](https://github.com/leanprover-community/mathlib4/blob/360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56/Mathlib/Computability/TuringMachine/Computable.lean#L145-L153)
   rename individual symbols.
4. **Halting and time.** The target `some [M.outputAlphabet.symm b]`
   requires a halting configuration with exactly one output symbol.
   Mathlib's [`TM2OutputsInTime`](https://github.com/leanprover-community/mathlib4/blob/360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56/Mathlib/Computability/TuringMachine/Computable.lean#L108-L137)
   uses [`StateTransition.EvalsToInTime`](https://github.com/leanprover-community/mathlib4/blob/360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56/Mathlib/Computability/StateTransition.lean#L255-L267).
   `Nonempty` asserts that there is a run from the specified initial
   configuration to that target in at most the displayed number of
   applications of [`TM2.step`](https://github.com/leanprover-community/mathlib4/blob/360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56/Mathlib/Computability/TuringMachine/StackTuringMachine.lean#L127-L173).

The algorithm, compiler, intermediate size estimates and step counts
are proved internally. No separate estimate for a table operation is
needed to infer the running time from these statements.

## Verification

The project pins Lean and Mathlib to `v4.32.0-rc1`. From `lean-proofs` in
a fresh checkout, run

```sh
lake exe cache get
lake build
```

The default build checks both entry points. Use `lake build Theorem1` or
`lake build Theorem1a` to check one. To replay the project modules through
the Lean kernel after building, run `lake env leanchecker BDR Theorem1 Theorem1a`.
The replay can use substantial memory. To limit parallelism in PowerShell,
set `$env:LEAN_NUM_THREADS = '2'` before that command.

The following commands display the statements and their axiom reports
in a Lean file.

```lean
import Theorem1
import Theorem1a

#print BDR.degreeInput
#check BDR.degreeInput_injective
#check BDR.theorem_1_bounded
#check BDR.theorem_1a_bounded
#print BDR.Decision1TM
#print BDR.Decision1aTM
#check BDR.theorem_1_tm
#check BDR.theorem_1a_tm
#print axioms BDR.theorem_1_bounded
#print axioms BDR.theorem_1a_bounded
#print axioms BDR.theorem_1_tm
#print axioms BDR.theorem_1a_tm
```

The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## How Lean counts the steps

The two searches share a table algorithm. Its transitions inspect pairs
of entries, and a single inspection may itself involve many scans. The
proof controls this cost in three stages.

1. [TMProgram](BDR/TMProgram.lean) describes programs on four working
   stacks. [TMInstruction](BDR/TMInstruction.lean) and
   [TMCompiler](BDR/TMCompiler.lean) compile each action or guard to
   one TM2 step. A fifth stack receives the answer in one final step.
   A TM2 step executes one finite statement, which can contain several
   elementary stack operations.
2. [TMPoly](BDR/TMPoly.lean) defines `Can E f`. A single program must
   compute $f$ throughout the input family $E$ in at most $(N+2)^k$
   steps for a fixed $k$, where $N$ is a reference size. During a search
   $N$ can be a bound on the whole enumeration. [TMLoop](BDR/TMLoop.lean)
   accounts for the iterations and the lengths of intermediate words.
   The proofs build arithmetic, lists, subsets and bounded searches
   from these operations.
3. [TMEntries](BDR/TMEntries.lean) reconstructs entries from short codes.
   It checks the entry conditions and permits repeated representations.
   [TMUpdates](BDR/TMUpdates.lean) implements all the transition tests.
   [TMTable](BDR/TMTable.lean) filters the original list in every round,
   so a round never stores a larger list. The proof charges for all
   enumerated codes, including rejected and repeated representations.

[TMScan](BDR/TMScan.lean) and [TMWrapper](BDR/TMWrapper.lean) count the
input symbols and separators. A word longer than $n(n+1)$ can be rejected
before any repeated scans. For shorter inputs the [binary decoder](BDR/TMInput.lean)
caps each degree at $n$, preserving the range check. [TMDecision](BDR/TMDecision.lean)
handles the small cases and absorbs the fixed polynomial overhead into
the double exponential.

## The grade search for Theorem 1

[TMGradeSearch](BDR/TMGradeSearch.lean) uses the original grade search.
[TMGradeCapacity](BDR/TMGradeCapacity.lean) computes the width parameters,
and [TMGradeTests](BDR/TMGradeTests.lean) enumerates and checks the labels.
For Theorem 1a, see the [appendix guide](Appendix.md) for the separate
block search and the balanced exchange lemma.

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
8. [TableBound](BDR/TableBound.lean) sets the capacity using this width
   bound, proves the decision criterion and bounds the number of code
   pairs using the exact code count and [Bounds](BDR/Bounds.lean).
