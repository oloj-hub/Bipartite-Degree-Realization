# From CNF satisfiability to bipartite degree realization

The input to BDR is a single list. A realizing graph may put any
occurrence of a degree on either shore. The difficulty is to use that
freedom for the truth assignment while preventing it from changing
which clauses are tested.

Start with [Lemma 1.5](Lemma1_5.lean) for the unconditional reduction.
[Theorem 1.4](Theorem1_4.lean) uses it to obtain the conditional lower
bound. Both statements use the same degree encoding as the algorithms.
See the [verification guide](README.md#checking-the-lower-bound) for the
CNF encoding and instructions for checking the statements.

| Result | Lean statement | Assumption |
| --- | --- | --- |
| Lemma 1.5, reduction with time and size bounds | `BDR.lemma_1_5` | None |
| Theorem 1.4, time lower bound | `BDR.theorem_1_4` | Deterministic polynomial-size CNF-ETH |

Under polynomial-size CNF-ETH, Theorem 1.4 rules out a running time of
$O(2^{2^{\delta(\log_2 n)^{1/3}}})$ for some real $\delta>0$, even
on graphical inputs. The bound counts transitions of finite deterministic
TM2 machines. Only the final step budget is rounded down. The proof
does not address randomized machines or hardness under polynomial-time
Turing reductions.

## Two short proofs to read first

[Reduction.lean](BDR/Lower/Reduction.lean) defines `degreeList F` by
sorting the multiset produced from $F$. Its proof of correctness has
two independent parts.

* `degreeBag_spec` works for **every ordering** of the multiset.
  A satisfying assignment supplies two matrices with exact margins.
  In the converse direction, a bipartite realization gives a weaker
  system of inequalities. The construction tolerates the error
  allowed by this system. `degreeList_spec` specializes the result to
  the sorted list.
* `prints_degreeList` proves that one machine writes **this particular
  list** within the time bound. The proof fixes the machine and the
  constant before quantifying over the formulas. It charges for every
  occurrence of every degree.

For example, suppose the formula is unsatisfiable. The following
short check shows why the reduction can still call a decider that
expects a graphical input. It uses the standard library's `Unsat`
predicate and needs no complexity hypothesis.

```lean
import Lemma1_5

open BDR.Lower

example {v : ℕ} (F : Std.Sat.CNF (Fin v)) (h : F.Unsat) :
    graphical (degreeList F).get ∧ ¬ bipartite (degreeList F).get := by
  obtain ⟨validList, iffSat⟩ := degreeList_spec F
  refine ⟨validList.2.2, fun hb => ?_⟩
  obtain ⟨a, ha⟩ := iffSat.mpr hb
  exact Bool.false_ne_true ((h a).symm.trans ha)
```

To see where CNF-ETH enters, skip to [the running time](#the-running-time).

## How a cut compares two walks

A walk starts and ends at zero. Its step lengths are given, and we
choose a sign for each step. At specified times two neighboring walks
must have the same height. For instance, after steps of lengths $1,3$ a
walk can be at $-4,-2,2$ or $4$. A meeting with a walk at height $2$
forces the signs $-,+$. [Walk.Path](BDR/Lower/Walk.lean) states these
requirements for all lines and times.

To see why a degree sequence can express such a test, take a matrix
with $m$ columns, row sums $r_i$ and column sums $c_j$. For selected
rows $I$ and columns $J$, the rows can place at most $|I|(m-|J|)$
ones outside $J$. The column sums bound the rest. Thus

$$
\sum_{i\in I}r_i \le |I|(m-|J|)+\sum_{j\in J}c_j.
$$

Write $x_i=m-r_i$ and $y_j=c_j$. The slack is now

$$
\sum_{i\in I}x_i+\sum_{j\in J}y_j-|I||J|.
$$

With the counts fixed, a change of a coordinate changes the slack
by the same amount. [Cuts](BDR/Lower/Cuts.lean) and
[Panels](BDR/Lower/Panels.lean) use this identity for multisets, so
repeated degrees retain their multiplicities.

Comparison $i$ involves walks $i$ and $i+1$. Put the even comparisons
on matrix $A$ and the odd ones on $B$. Each interior walk then
participates once on each matrix. A step contributes a pair
of coordinates, one above and one below a common center. If the pair
splits, choosing one coordinate for one comparison leaves the opposite
change for the other. A cut after $k$ steps can therefore read the
difference of two prefix sums. [Chain](BDR/Lower/Chain.lean) records
which occurrences are shared and how the slack of one comparison
passes to the next on the same matrix.

A cut gives a one-sided inequality. How can it force equality?
At every required meeting and every final step, a large coefficient
prevents the tested difference from being negative. A smaller digit
records the **sum** of all the tested differences. Balance forces
this digit to vanish, so every one of them is zero.
[Frequency](BDR/Lower/Frequency.lean) computes the coefficient of a
step by evaluating this sum with just that step set to one.
[Compare](BDR/Lower/Compare.lean) and [Meetings](BDR/Lower/Meetings.lean)
recover all meetings, including the return to zero.

## Why every realization gives the intended comparisons

The preceding argument presupposes the right counts and one occurrence
from each pair. The proof recovers these facts from the outside in.

1. **Find the matrices.** A [tight cut](BDR/Lower/Rectangles.lean)
   on the high-degree vertices leaves two rectangular blocks. Labels
   on four distinguished vertices and their helpers force the
   dimensions of the blocks. [Smaller corrections](BDR/Lower/Pins.lean)
   keep the prescribed occurrences on their intended matrices.
   [Boards.backward](BDR/Lower/Boards.lean) obtains equal totals and
   a deficit of at most $g$ in each cut, for a chosen tolerance $g$.
   This bound on cuts suffices throughout the converse.
   [Boards.forward](BDR/Lower/Boards.lean) uses exact inequalities.
2. **Recover the counts.** A single extra row changes the product
   $|I||J|$ and could mask a step. Large gaps between consecutive
   groups expose such changes. [ApproximateCounts](BDR/Lower/ApproximateCounts.lean)
   bounds the errors by repeatedly splitting intervals in half.
   [ExactCounts](BDR/Lower/ExactCounts.lean) then alternates the row
   and column tests. Once a column count is fixed, it fixes the next
   row count, which fixes the next column count. The
   [strips](BDR/Lower/StripCounts.lean) at the ends of the groups
   isolate the central squares. [RecoverChain](BDR/Lower/RecoverChain.lean)
   passes the original error allowance on to the chain.
3. **Keep the auxiliary degrees in place.** The leaves of an ordered
   binary tree index the step times. [Digits](BDR/Lower/Digits.lean)
   uses the path to a leaf to separate changes of the step pairs from
   changes of the auxiliary entries, called markers. A move of one
   marker in each direction might cancel in the ordinary sum. The
   [reversed scales](BDR/Lower/Scales.lean) give both moves positive
   weight modulo the same integer. The sum of all possible weights
   is smaller than the modulus. Since balance makes the sum zero
   modulo that integer, [NoFlow](BDR/Lower/NoFlow.lean) forbids any move.
4. **Split the pairs.** Fix a time and read the corresponding cut
   on each comparison. [Trial](BDR/Lower/Trial.lean) puts its inequality
   in the form $0\le u_i-u_{i+1}+e_i$. Here each $u_i$ is a multiple of
   a common scale $H$, and $e_i<H$. An increase in $u_i$ would be at
   least $H$, so the $u_i$ are nonincreasing. The two stationary end
   walks give zero at both ends. Thus every $u_i$ vanishes at every
   cut, including the initial one. Now consider the first pair on a
   line that fails to split. At the cut just after its leaf, the extra
   or missing copy contributes the nonzero distance from its center
   to the cut, with one of the two signs. All earlier pairs on the line
   contribute zero. This contradicts $u_i=0$.
   [CoreBackward](BDR/Lower/CoreBackward.lean) reads off the signs
   and applies the meeting tests.

[PlanTree](BDR/Lower/PlanTree.lean) summarizes the two directions.
A satisfying assignment works with zero error. Recovering an assignment
still works with error $g$.

Graphicality has an independent proof. [Graph](BDR/Lower/Graph.lean)
partitions the high-degree vertices into two equal sets and adds all
edges between these sets. It realizes the remaining degrees by edges
between high-degree and low-degree vertices. This proves the promise
without choosing any signs.

## How the formula supplies the walks

The construction uses a short program on neighboring registers, each
holding one of three colors. First,
[Color](BDR/Lower/Color.lean) expresses the clause tests by inequalities
between colors. Only variables that occur need storage. This matters
when the number of variables in the binary header is large compared
with the formula length.

To test two distant registers, move the first next to the second,
test them and undo the exchanges. [Switch.table](BDR/Lower/Switch.lean)
checks the possible states of three neighboring registers by `decide`.
[Exchange](BDR/Lower/Exchange.lean) and [Route](BDR/Lower/Route.lean)
prove that this works in a line of any length and leaves all the data
ready for the next test.

Read the color of a walk as its height modulo three. Four steps suffice
for each instruction.

| Step lengths | Effect on the color |
| --- | --- |
| $3,3,3,3$ | Keep it |
| $1,3,3,3$ | Change it |
| $1,1,1,1$ | Choose freely |

For example, in the second row the last three changes vanish modulo
three, while the first contributes $1$ or $-1$. For the converse, every
permitted transition can use the same three representative heights
$0,-2,2$. Thus equal colors can meet at equal heights.
[`problem_iff`](BDR/Lower/FormulaWalk.lean) combines the
two directions.

## The running time

Write $s$ for the input word length. The number of step times is a
power of two bounded by a polynomial in $s+2$. Hence the tree depth
$d$ is $O(\log(s+2))$. Each path uses $O(d)$ digits in a polynomial
base, giving $\log H=O((\log(s+2))^2)$. The scale increases by at most
a factor $H^2$ per level. Over $d$ levels this gives the cubic logarithm.
[TreeBudget](BDR/Lower/TreeBudget.lean) proves the estimate.

[Budget](BDR/Lower/Budget.lean) allows the programs a fixed polynomial
in $2^{\lfloor\log_2(s+2)\rfloor^3}$. This budget covers generation
of the [tree](BDR/Lower/WriteTree.lean) and the
[boards](BDR/Lower/GenerateBoards.lean), [ordering the degrees](BDR/Lower/PrintOrder.lean)
and [writing the output word](BDR/Lower/Transducer.lean).
[Composition](BDR/Lower/Composition.lean) transfers that word $y$
between the two machines in $4|y|+2$ extra steps and proves finiteness
of every work alphabet.

The proof first works with integer exponents to count machine steps.
For the promised formulas with an integer clause exponent $c$,
[Transfer](BDR/Lower/Transfer.lean) proves $s+2\le v^{c+8}$.
Thus for a fixed $D$ the number $n$ of degrees and the construction
time are at most
$2^{(D\lfloor\log_2 v\rfloor)^3}$. With $K=2D$ the exponent in the
hypothetical BDR running time satisfies

$$
2^{\lfloor\sqrt[3]{\lfloor\log_2 n\rfloor}/K\rfloor}
\le \sqrt{v}.
$$

The total time, including the transfer, is $O(2^{\lfloor v/k\rfloor})$
for every fixed positive integer $k$. This contradicts the integer
form of CNF-ETH used in the internal lemma
[`lower_bound`](BDR/Lower/Reduction.lean).

In [RealTransfer](BDR/Lower/RealTransfer.lean), `cnfETH_iff` proves
that this hypothesis is equivalent to the one in Theorem 1.4.
The lemma `lower_real` takes $\delta=1/(2K)$. With this choice,
`rates_bdr` shows that a machine meeting the bound in Theorem 1.4
would also meet the integer bound after adjusting the multiplicative
constant.

### Source of the composition proof

The project keeps its pinned Lean and Mathlib versions.
[Composition.lean](BDR/Lower/Composition.lean) adapts the TM2 construction
from [Mathlib PR 44441](https://github.com/leanprover-community/mathlib4/pull/44441)
at commit `9b5223d224de9a3f70abf925f5b9a16fad6a03ac` and adds the
finite-alphabet argument. The source header records the changes and the
[Apache 2.0 license](BDR/Lower/LICENSE-Mathlib) accompanies the file.
