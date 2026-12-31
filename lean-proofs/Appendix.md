# Lemma A.3 on balanced exchanges

The [block search](UpperBounds.md#why-blocks-give-the-cube-root)
needs one combinatorial fact. If too many comparisons remain after
grouping the grades, their ordered tracks give a marked grid.
An exchange in that grid would improve the split chosen in the
proof of completeness. This guide explains the exchange lemma
independently of the search.

## The balanced exchange lemma

[`BDR.lemma_A_3`](BDR/GridLog.lean) is an alias for
`BDR.Sharp.balanced_exchange`. There are absolute constants $c>0$
and $T_0$ such that every marked grid with $H$ rows and $q$ marks
per row admits a balanced exchange whenever

$$
T\ge T_0,\qquad H\ge T^5+2,\qquad q\ge 2^{3000T},
\qquad \log_2 n\le cT^3.
$$

The parameter $n$ bounds both the positions and the number of tokens
in each row. The key point is the cube. For the same dimensions,
the [two-row argument](BDR/GridTwoRows.lean) already gives an
exchange for $T\ge 3$ and $\lfloor\log_2 n\rfloor\le T^2$.

### What is given?

Read [`MarkedGrid`](BDR/MarkedGrid.lean) starting with its last two
fields. The marks in each row occur at strictly increasing positions.
Each token has a position and one of two types, `up` or `down`.
Different tokens may occupy the same position.

* **Supply.** A long interval between two interior marks in a row
  guarantees many tokens in the neighboring row. More precisely, for
  two consecutive rows and columns $a<b$ with a spare column at
  either end, let $d$ be the distance between marks $a$ and $b$ in
  the lower row. The upper row must contain at least $d$ `down`
  tokens between marks $a-1$ and $b+1$, including the endpoints.
  The same condition with the rows interchanged holds for `up`
  tokens.
* **Local balance.** Strictly between every two consecutive marks
  there is a `GridPacket`. It consists of a nonempty sequence of
  pairs, each containing an `up` and a `down` token at distinct
  positions. Both positions of a pair precede both positions of
  the next pair. The two types have equal position sums. The grid
  lemma itself requires no bound on packet size.

### What must be found?

A **visit** is a closed window in one row with marks as endpoints.
We need a nonempty family of visits. Each must avoid the first and
last rows and the first and last marks. On each row the windows must
be disjoint. Within each visit choose equally many tokens of each
type. Write $U$ and $D$ for the selected `up` and `down`
tokens, and $p_v$ for the position of token $v$. The gain is

$$
g=\sum_{v\in D}p_v-\sum_{v\in U}p_v.
$$

To see why the gain alone is insufficient, move a cutoff $s$ across
the window. Before it enters the window no token has contributed.
After it leaves, the equal cardinalities cancel the terms in $s$,
leaving $g$. The **profile** records what happens in between.
For every real $0\le s\le n$ we require

$$
0\le \sum_{v\in U}\max(s-p_v,0)-
      \sum_{v\in D}\max(s-p_v,0)\le g.
$$

Each visit must have positive gain. Match its units of gain with
units at visits in neighboring rows. The lower visit must lie to
the left of the upper one, with at least one intervening column.
Lean records the number of units matched along each edge. The sum
of the incident multiplicities at a visit must equal its gain.

These conditions have separate jobs in [NoExchange](BDR/NoExchange.lean).
Matching the units preserves the totals on the two sides. The order
of the windows and the profile bounds protect the comparisons at
intermediate cutoffs. [VisitPotential](BDR/VisitPotential.lean)
then gives a strict improvement.

## Where the corrections come from

A packet has zero gain. How can it help match a positive gain?
Take packets from two successive gaps. The first `up` token of the
first packet and the last `down` token of the second give positive
gain. All the remaining tokens together give its negative. Choosing
neither gives zero. [`GridPacket.reversible`](BDR/GridPackets.lean)
also controls the profile of each choice.

[GridGroups](BDR/GridGroups.lean) finds disjoint groups of swaps
with the same gain. The counting argument fixes a size and a sum.
A maximal disjoint family meets every other set of that size and
sum. Removing a shared index reduces the count to smaller sets.
[GridPrimary](BDR/GridPrimary.lean) uses these groups to supply
multiples of a common gain. [GridCorrections](BDR/GridCorrections.lean)
and [GridRealize](BDR/GridRealize.lean) combine them with signed
corrections while keeping the final profile between zero and the
required gain.

## How the proof fits together

Suppose the lemma fails. We can restrict to the first $T^5+2$ rows
and the first $2^{3000T}$ marks in each row. Put
$L=\lfloor\log_2 n\rfloor$ and $D_T=1+\lceil\log_{2^T} n\rceil$.
[MarkedGrid](BDR/MarkedGrid.lean) and [GridTwoRows](BDR/GridTwoRows.lean)
reduce the failure to a sequence of grids without exchanges for which
$T^2<L$, $L+1\le T^3$ and $T^2/D_T$ is unbounded. Choose a grid
far enough along this sequence.

The useful starting point is [`exchange_of_bounds`](BDR/GridReduction.lean).
It takes one [sample](BDR/GridSample.lean) from each of $2^{10T}$
disjoint groups of columns called superblocks. A sample records
nested intervals and the sizes of the available corrections.
The same sample is used for all the tests. In the absence of an
exchange each of the following three classes has size at most $2^{9T}$.

1. **Samples failing the single-edge test.**
   [GridSingle](BDR/GridSingle.lean) keeps a visit with many
   correction sizes fixed. Repetition of the neighboring swap data
   would let us move the other visit to a different superblock,
   putting the two endpoints in the required order.
2. **Survivors failing the test on two trajectories.** A trajectory
   follows choices of rows through nested intervals.
   [GridConfig](BDR/GridConfig.lean) and [GridExtract](BDR/GridExtract.lean)
   encode the failures. Repeated labels let
   [GridHighOrder](BDR/GridHighOrder.lean) place the visits in
   distinct superblocks. [GridHighAssembly](BDR/GridHighAssembly.lean)
   and [GridHighPath](BDR/GridHighPath.lean) obtain an exchange on
   the resulting tree.
3. **Samples passing both tests.** [GridCommon](BDR/GridCommon.lean)
   finds a common interval of rows. [GridGrowth](BDR/GridGrowth.lean)
   and [GridTrial](BDR/GridTrial.lean) force one of three terminal
   conditions. [GridTrialMix](BDR/GridTrialMix.lean) orders the
   visits on a tree with three arms. [GridMixedEnd](BDR/GridMixedEnd.lean)
   rules out the three cases using the
   [determinant tests](BDR/GridDeterminants.lean).

The three classes cannot cover the samples since
$3\cdot 2^{9T}<2^{10T}$. The tree arguments use
[GridExchange](BDR/GridExchange.lean) for the integer constraints
and [GridRealize](BDR/GridRealize.lean) for the actual tokens.
[GridBalanced](BDR/GridBalanced.lean) combines the bounds.

## Checking the exchange lemma separately

The algorithm uses `BDR.Sharp.balanced_grid`. Its type
[`BalancedGridLemma`](BDR/MarkedGrid.lean) uses a positive integer
$a$ and the hypothesis $a(L+1)\le T^3$. [GridLog](BDR/GridLog.lean)
takes $c=1/(2a)$ and raises the threshold to at least $2a$ to allow
for rounding. [GridInterpolation](BDR/GridInterpolation.lean) extends
the integer profile bounds to all real cutoffs because each token's
contribution is affine between consecutive integers.

After `lake build BDR.GridLog`, use the following in a Lean file.

```lean
import BDR.GridLog

open BDR.Sharp

#print MarkedGrid
#print GridPacket
#print GridVisit.Interior
#print GridVisit.Separated
#print GridVisit.Edge
#print MarkedGrid.incident
#print GridSelection.Inside
#print GridSelection.gain
#print GridSelection.realProfile
#check BDR.lemma_A_3
#print axioms BDR.lemma_A_3
```

For the integer conditions used by [`uniform_decision`](BDR/BlockDecision.lean),
see `MarkedGrid.Realizes` and `MarkedGrid.HasExchange` in
[MarkedGrid](BDR/MarkedGrid.lean).
