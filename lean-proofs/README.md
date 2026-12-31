# Bipartite degree realization in Lean

Given a list of degrees, does a simple bipartite graph realize it?
The input specifies no bipartition. Lean verifies two decision
algorithms, an unconditional reduction from CNF satisfiability and
a matching lower bound under polynomial-size CNF-ETH. All running
times count transitions of Mathlib's deterministic TM2 machines.

For verification, [check the statements](#what-to-check-by-hand)
and [run Lean](#verification). The proof guides are independent of
these checks.

| Proof guide | Question |
| --- | --- |
| [Upper bounds](UpperBounds.md) | How does grouping grades into blocks improve the square root to a cube root? |
| [Lower bound](LowerBound.md) | How does a single degree list encode a formula? |
| [Appendix](Appendix.md) | Why does a sufficiently large marked grid admit a balanced exchange? |

## Results

### Upper bounds

For each theorem one machine and one positive integer $B$ work for
every $n\ge2$ and every list of $n$ degrees below $n$. Write
$L=\lfloor\log_2 n\rfloor$.

| Result | Lean theorem | TM2 step bound |
| --- | --- | --- |
| [Theorem 1.2](Theorem1_2.lean) | `BDR.theorem_1_2` | $2^{2^{B\lfloor\sqrt{L}\rfloor}}$ |
| [Theorem 1.3](Theorem1_3.lean) | `BDR.theorem_1_3` | $2^{2^{B\lfloor\sqrt[3]{L}\rfloor}}$ |

Both proofs establish the existence of decision machines. The project
provides no executable solver or graph reconstruction routine.

### Arbitrary nonnegative degrees

The general statements in [TMStatement](BDR/TMStatement.lean) also
cover $n=0,1$ and arbitrarily large degrees. The bound is
$B\,|x|+2^{2^{B(r+1)}}$, where the linear term pays for reading
the encoded input $x$. Lean takes `Nat.log 2 0` to be zero.

| Lean theorem | Statement | $r$ |
| --- | --- | --- |
| `BDR.theorem_1_2_tm` | `BDR.Decision1_2TM` | $\lfloor\sqrt{L}\rfloor$ |
| `BDR.theorem_1_3_tm` | `BDR.Decision1_3TM` | $\lfloor\sqrt[3]{L}\rfloor$ |

### CNF-ETH lower bound

* [Lemma 1.5](Lemma1_5.lean) (`BDR.lemma_1_5`) gives one machine that
  maps each CNF formula to a graphical sequence with a bipartite
  realization exactly when the formula is satisfiable. For encoded
  input length $s$, a single constant $C$ bounds the time, the number
  of degrees and the output length by $2^{(C\lfloor\log_2(s+2)\rfloor)^3}$.
* [Theorem 1.4](Theorem1_4.lean) (`BDR.theorem_1_4`) assumes deterministic
  polynomial-size CNF-ETH. For some real $\delta>0$ it rules out time
  $O(2^{2^{\delta(\log_2 n)^{1/3}}})$, even on graphical inputs.
  Only the final step budget is rounded down.

## What to check by hand

### Checking the upper bounds

The only project definition in the two main statements is
[`BDR.degreeInput`](BDR/TMStatement.lean). Its file imports only Mathlib.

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

### Checking the lower bound

[Lemma 1.5](Lemma1_5.lean) and [Theorem 1.4](Theorem1_4.lean)
use [`cnfInput`](BDR/Lower/Statement.lean) for formulas and
[`degreeInput`](BDR/TMStatement.lean) for degree lists. The
[reduction](BDR/Lower/Reduction.lean) and [machine composition](BDR/Lower/Composition.lean)
are unconditional. Only Theorem 1.4 assumes CNF-ETH.

1. **Formula.** A `Std.Sat.CNF (Fin v)` is an array of clauses.
   An assignment $a$ satisfies the formula if each clause contains a
   literal $(i,b)$ with $a(i)=b$. [`sat_iff`](BDR/Lower/Transfer.lean)
   deduces this condition from `Std.Sat.CNF.Sat`. Lemma 1.5 and
   Theorem 1.4 state it explicitly.
2. **Encoding.** The first integer is $v$, including unused variables.
   Variable numbers start at zero. A negative occurrence of $x_i$ has
   code $2(i+1)$, a positive one $2(i+1)+1$. The first bit therefore
   gives the sign and the remaining bits give $i+1$. A zero ends each clause.
   For example, $(x_0\lor\neg x_1)\land x_2$ with $v=3$ gives
   `[3, 3, 4, 0, 7, 0]`. Apply `degreeInput` to this list. The theorem
   [`cnfInput_injective`](BDR/Lower/Transfer.lean) shows that the word
   determines the variable count and formula uniquely. With $v=0$,
   `[0]` represents the empty conjunction and `[0, 0]` a single empty clause.
3. **Hypothesis.** For some real $c,\rho>0$ no finite deterministic
   TM2 decides satisfiability in at most $A\,2^{\rho v}$ steps for
   any fixed $A>0$ on all formulas with $v\ge 2$ and at most $v^c$
   clauses. Each clause lists its signed literals without repetition.
   Both signs of a variable may occur. There is no fixed width bound.
   [`cnfETH_iff`](BDR/Lower/RealTransfer.lean) proves that this
   hypothesis is equivalent to the one used internally in the
   [running-time proof](LowerBound.md#the-running-time).
4. **Promise.** The reduction works for every formula, including
   formulas outside this family. Its output is a list of $n\ge 2$
   degrees, all below $n$. Some simple graph realizes this list even
   when the formula is unsatisfiable. The BDR decider receives only
   the degree sequence, with repetitions and no prescribed shores.

## Verification

The project pins Lean and Mathlib to `v4.32.0-rc1`. From `lean-proofs` in
a fresh checkout, run

```sh
lake exe cache get
lake build
```

The default build checks all four results. Each file is also a separate
Lake target. For example, `lake build Lemma1_5` checks the unconditional
reduction on its own. To check Theorem 1.4 together with the reduction
and replay their modules through the Lean kernel, run

```sh
lake build Theorem1_4
lake env leanchecker BDR.Lower Lemma1_5 Theorem1_4
```

For a replay of the whole project after the default build, run

```sh
lake env leanchecker BDR Theorem1_2 Theorem1_3 Theorem1_4 Lemma1_5
```

The replay can use substantial memory. To limit parallelism in PowerShell,
set `$env:LEAN_NUM_THREADS = '2'` before running the checker.

### Inspecting the statements

Save the following as `Check.lean` and run `lake env lean Check.lean`
from `lean-proofs`. The expected axioms are `propext`,
`Classical.choice` and `Quot.sound`. CNF-ETH appears as an explicit
hypothesis of Theorem 1.4.

```lean
import Theorem1_2
import Theorem1_3
import Lemma1_5
import Theorem1_4

#print BDR.degreeInput
#print BDR.Lower.cnfInput
#print BDR.Lower.tokens
#print BDR.Lower.literalCode

#check BDR.theorem_1_2
#check BDR.theorem_1_3
#check BDR.lemma_1_5
#check BDR.theorem_1_4

#print axioms BDR.theorem_1_2
#print axioms BDR.theorem_1_3
#print axioms BDR.lemma_1_5
#print axioms BDR.theorem_1_4
```

<details>
<summary>Additional checks for the encodings, general bounds and intermediate results</summary>

Append these commands to the same file.

```lean
#check BDR.degreeInput_injective
#print BDR.Decision1_2TM
#print BDR.Decision1_3TM
#check BDR.theorem_1_2_tm
#check BDR.theorem_1_3_tm
#print axioms BDR.theorem_1_2_tm
#print axioms BDR.theorem_1_3_tm
#check BDR.lemma_A_3
#print axioms BDR.lemma_A_3

#check BDR.Lower.cnfInput_injective
#check BDR.Lower.sat_iff
#check BDR.Lower.degreeBag_spec
#check BDR.Lower.degreeList_spec
#print BDR.Lower.prints
#check BDR.Lower.prints_degreeList
#check BDR.Lower.cnfETH_iff
#check BDR.Lower.Link.composition
#print axioms BDR.Lower.degreeList_spec
#print axioms BDR.Lower.prints_degreeList
#print axioms BDR.Lower.Link.composition
```

</details>
