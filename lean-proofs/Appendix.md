# The decision part of Theorem 1a

The block search groups consecutive grades so that a smaller table
suffices. Listing the possible assignments within a block takes more
work than testing an individual grade. The proof bounds the lists at
every intermediate stage and charges for constructing and using them.

[Theorem1a](Theorem1a.lean) proves `BDR.theorem_1a_tm : BDR.Decision1aTM`
and its equivalent entry point `BDR.theorem_1a_decision`. For $n\ge 2$
with all degrees below $n$, `BDR.theorem_1a_bounded` gives the bound
$2^{2^{B\lfloor\sqrt[3]{\lfloor\log_2 n\rfloor}\rfloor}}$ in Mathlib TM2 steps.
One machine and one constant $B$ work for all such inputs. The
[general statement](BDR/TMStatement.lean) also covers smaller inputs
and arbitrarily long degrees.

For the decision result, follow the [hand-check list](README.md#what-to-check-by-hand).
The exchange lemma has a separate statement and checklist below.

## What is checked

* [BlockDecision](BDR/BlockDecision.lean) proves that every accepting run
  certifies a simple bipartite graph of the prescribed degrees. With capacity
  $n$ the equivalence holds for all inputs, including empty ones.
* [BlockCount](BDR/BlockCount.lean) proves that every entry has a unique
  canonical code and gives the following size bound. For each fixed
  $C,p$ there is one $B$ for all $n\ge2$ and all inputs passing the range
  check. Write $k=\mathtt{capacity}(C,n)$, $L=\lfloor\log_2 n\rfloor$,
  $r=\lfloor\sqrt[3]{L}\rfloor$ and let $M_m$ count all codes, including
  failures, for the table with $m+1$ blocks and capacity $k$.

  $$\left(\sum_{m=0}^n M_m^2\right)n^{p(L+1)}\le 2^{2^{Br}}.$$

* [BlockTracks](BDR/BlockTracks.lean) and [BlockFits](BDR/BlockFits.lean)
  give completeness at the smaller capacity whenever every marked grid
  of the indicated dimensions has an exchange. The proof includes
  [the packet condition](BDR/MarkedRows.lean), [supply](BDR/MarkedSupply.lean)
  and [the contradiction to maximality](BDR/NoExchange.lean) for general
  balanced exchanges involving multiple windows and rows.
* [GridTwoRows](BDR/GridTwoRows.lean) proves that an exchange exists when
  $T\ge3$, $L\le T^2$, $H\ge T^5+2$ and $q\ge 2^{3000T}$.

## The balanced exchange lemma

[GridLog](BDR/GridLog.lean) gives `BDR.Sharp.balanced_exchange` in the
form used in the paper. There are absolute constants $c>0$ and $T_0$.
For $T\ge T_0$, a marked grid with $H\ge T^5+2$, $q\ge 2^{3000T}$ and
$\log_2 n\le cT^3$ has a balanced exchange.

The algorithm uses `BDR.Sharp.balanced_grid` in
[GridBalanced](BDR/GridBalanced.lean). Its type
[`BalancedGridLemma`](BDR/MarkedGrid.lean) uses a positive integer $a$
and the hypothesis $a(L+1)\le T^3$. Taking $c=1/(2a)$ and increasing
the threshold to at least $2a$ absorbs the rounding. The profile
inequalities extend from integer to real positions by
[linear interpolation](BDR/GridInterpolation.lean). Lean checks both
conversions.

### How the proof fits together

Suppose a grid has no exchange. The reduction in
[GridTwoRows](BDR/GridTwoRows.lean) and [MarkedGrid](BDR/MarkedGrid.lean)
shows that failure of a uniform bound would give such grids with
$L+1\le T^3$ and arbitrarily large $T^2/D$, where
$D=1+\lceil\log_{2^T} n\rceil$. Choose one sufficiently far along this
sequence. [GridReduction](BDR/GridReduction.lean) takes one
[sample](BDR/GridSample.lean) from each of $2^{10T}$ superblocks.
Each of the following three disjoint classes has size at most $2^{9T}$.

1. [GridSingle](BDR/GridSingle.lean) bounds the samples failing the
   single-edge test. A repeated primary type lets one move the adjacent
   visit while keeping the packet corrections at the original visit.
2. [GridConfig](BDR/GridConfig.lean) bounds the survivors failing a
   two-trajectory test. [GridExtract](BDR/GridExtract.lean) extracts
   the labels and [GridHighOrder](BDR/GridHighOrder.lean) places the
   visits in distinct superblocks. The ordered tree gives an exchange
   by [GridHighAssembly](BDR/GridHighAssembly.lean) and
   [GridHighPath](BDR/GridHighPath.lean).
3. The remaining samples pass both tests. [GridCommon](BDR/GridCommon.lean)
   finds a common interval of rows. [GridGrowth](BDR/GridGrowth.lean)
   and [GridTrial](BDR/GridTrial.lean) force one of the three terminal
   conditions. [GridTrialMix](BDR/GridTrialMix.lean) orders a tree
   with three arms, retaining the terminal conditions.
   [GridMixedEnd](BDR/GridMixedEnd.lean) rules out all three using
   [the determinant tests](BDR/GridDeterminants.lean).

Since $3\cdot 2^{9T}<2^{10T}$, the three classes cannot cover the
superblocks. This excludes the sequence and proves the uniform bound.

The tree arguments use [integer exchanges](BDR/GridExchange.lean)
and [their realization by actual token selections](BDR/GridRealize.lean).
The formalization also gives a short [equal-groups proof](BDR/GridGroups.lean).
For a fixed size and sum, a maximal disjoint family meets every set of
that size and sum. Removing a shared index reduces the counting problem
to sets of smaller size.

### Checking the exchange lemma separately

To cite this lemma on its own, compare `BDR.Sharp.balanced_exchange` in
[GridLog](BDR/GridLog.lean) with the appendix. Its objects are defined
in [MarkedGrid](BDR/MarkedGrid.lean).

* `GridPacket` and `MarkedGrid` specify the data. Rows and columns start
  at zero. Token IDs distinguish repeated positions.
* `GridVisit.Interior`, `GridVisit.Separated` and `GridVisit.Edge` give the
  allowed visits and edges. An edge multiplicity counts matched units.
  `MarkedGrid.incident` gives the required gain at a visit.
* `GridSelection`, `GridSelection.Inside` and `GridSelection.gain` specify
  each local selection. The two token sets have equal size. Any
  bijection between them gives the same gain and profile.
  [`GridSelection.realProfile`](BDR/GridInterpolation.lean) is the sum
  of positive-part differences at an arbitrary real argument.

The integer formulation used to prove the decision bound packages the
conditions as `MarkedGrid.Realizes` and `MarkedGrid.HasExchange`.

## How the machine realizes the bound

[TMBlockSearch](BDR/TMBlockSearch.lean) uses `uniform_decision` to fix
one $C$ from the grid lemma. For each $m=0,\ldots,n$ the public path
indexes $m+1$ blocks. The search stores ranges of cutoff blocks in
place of the paper's entry and exit times. [RangeWidth](BDR/RangeWidth.lean)
accounts for the resulting factor of four in bag sizes.
[TMSharpCapacity](BDR/TMSharpCapacity.lean) computes the capacity
from the integer parameters in [SharpBudget](BDR/SharpBudget.lean).
The marked grid occurs only in the proof of correctness.

### Generating the labels

1. For each interval of grades, [TMAllocations](BDR/TMAllocations.lean)
   processes its input occurrences one at a time. It proposes both
   assignments of the next occurrence and keeps those satisfying
   [`Listed`](BDR/PacketList.lean). [TMAllocationLists](BDR/TMAllocationLists.lean)
   proves that the two lists are disjoint, that each list has no
   duplicates and that the stored family agrees with `buildAllocations`.
   The bound $n^{32(L+1)}$ therefore controls every intermediate list.
2. [TMSubsets](BDR/TMSubsets.lean) and [TMPacket](BDR/TMPacket.lean)
   enumerate the active positions and the two arrays of vertex indices
   in `HasSmallPacket`. The program tests the two sides, separation
   and equality of sums. Its loops use the bound on `packetLimit`.
3. [TMBlockLabels](BDR/TMBlockLabels.lean) combines each allocation with
   all choices for the other label fields. [TMProfiles](BDR/TMProfiles.lean)
   computes counts, excesses and the conditions linking neighboring
   profiles. [TMBlockTests](BDR/TMBlockTests.lean) checks the local
   inequalities at every required minimum.

### Evaluating the tables

For a fixed block count, [TMTable](BDR/TMTable.lean) performs $m+1$
rounds. Short codes cover every possible entry. The machine can retain
several representations of the same entry and charges for all the codes.
The next round is always a sublist of the original list.

The bound `all_codes_bound` with $p=32$ simultaneously controls
$n^{32(L+1)}$ and every $M_m$. The common
[machine construction](README.md#how-lean-counts-the-steps) proves that
all scans, tests and iterations take at most a fixed polynomial in this
common bound. [TMDecision](BDR/TMDecision.lean) absorbs that polynomial
by increasing the constant in the exponent and transfers the result
to `Turing.TM2OutputsInTime`. This last step includes the initial input
scan and the final output step.
