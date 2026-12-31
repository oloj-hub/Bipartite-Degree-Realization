# The two algorithms for bipartite degree realization

Given one list of degrees, how can we check whether some split of
the list gives a bipartite realization? Both algorithms describe a
split by a sequence of labels. They try to check the labels in an
order that lets them forget most of what they have seen.

The cost depends on two quantities. How many choices are there for
one label? How many labels must the search remember at once?
[Theorem 1.2](Theorem1_2.lean) uses a short label for each possible
degree. [Theorem 1.3](Theorem1_3.lean) spends more on each label and
needs fewer labels at once.

| Search | Theorem 1.2 | Theorem 1.3 |
| --- | --- | --- |
| One label describes | A single grade | A block of consecutive grades |
| Choices per label | $n^{O(1)}$ | $n^{O(\log n)}$ |
| Labels retained at once | $2^{O(\sqrt{\log n})}$ | $2^{O((\log n)^{1/3})}$ |
| Machine | [`gradeMachine`](BDR/TMGradeSearch.lean) | [`blockMachine`](BDR/TMBlockSearch.lean) |

The first three sections explain the common proof. For the improvement
in the exponent, compare [the two-row argument](#why-two-rows-give-the-square-root)
with [the block argument](#why-blocks-give-the-cube-root).
The [verification guide](README.md#what-to-check-by-hand) gives the
input conventions and the statements to check.

## One cutoff for each rank

For the analysis assume $n\ge 2$ and all degrees below $n$.
Split the $n$ input occurrences between two sides $S$ and $R$ of equal
degree sum $M$. Write $d_i$ for the degree of vertex $i$ and $E_S(x)$ for
the sum of $\max(d_i-x,0)$ over $i\in S$. Define $E_R$ similarly.
For each rank $y$ from $0$ to $n$ we need some integer $x$ in the
same range for which

$$
xy+E_S(x)+E_R(y)\le M.
$$

Why does this certify the split? Any $y$ vertices of $S$ need at
most $xy+E_S(x)$ edges. The other side can supply at most
$\sum_{i\in R}\min(d_i,y)=M-E_R(y)$. The displayed test puts the
upper bound on demand within that capacity.
[Realization](BDR/Realization.lean) derives all the rectangular cut
inequalities, and [Hall](BDR/Hall.lean) and [Matrix](BDR/Matrix.lean)
give the zero-one incidence matrix.

Conversely, in a realization, remove the $x$ vertices of $R$ whose
degrees exceed $y$. This removes $xy+E_R(y)$ edges. Each vertex of
$S$ loses at most $x$ edges, so at least $E_S(x)$ edges remain.
This proves the test for that $y$ ([Necessity](BDR/Necessity.lean)).
The argument works even when $y$ exceeds the size of $S$.

A **grade** is an integer from $0$ to $n$, including values
absent from the input. At grade $y$, a [label](BDR/Labels.lean) records the
number of degrees in $S$ strictly above $y$, their excess $E_S(y)$,
and the cutoff chosen for rank $y$. The drop in the count from
$y-1$ to $y$ gives the number of copies of degree $y$ in $S$.
[Allocation](BDR/Allocation.lean) shows that the adjacent checks
recover a split. Isolated vertices can go on either side.

We now need only local checks. At grade zero we check balance.
At grade $n$ the count and excess must vanish. At consecutive
grades we check the changes in both quantities. To check the
displayed inequality we need the labels at $y$ and its chosen $x$,
since subtracting $E_S(y)$ from the total excess gives $E_R(y)$.

## A table of partial certificates

Join consecutive grades by a path, called the **public path**.
A label can also request comparisons with other positions.
Join two distinct positions if either needs the other. This gives
the **witness graph** of a complete labeling ([Tests](BDR/Tests.lean)).
Its extra edges depend on the labels we are trying to find.

An entry of capacity $k$ records the processed positions and the
labels of at most $k$ of them. To extend an entry, introduce one
unprocessed position and choose its label.

1. Check all required comparisons among the available labels,
   including the new one. Reject the extension if the new label
   requests a processed position whose label has been forgotten.
2. Forget any labels whose requests have all been processed, keeping
   at most $k$ labels for the next round.

The first rule prevents a late request from escaping its check.
The second prevents us from discarding a label with an outstanding
request. [Soundness](BDR/Soundness.lean) recovers a valid labeling
from any run ending with every position processed and none retained.

How can we afford to record the processed set? A forgotten position
cannot be adjacent on the public path to an unprocessed one. Thus,
after removing the retained positions, each remaining interval is
entirely processed or entirely unprocessed. One bit per interval
suffices. [PublicPath](BDR/PublicPath.lean) and
[Enumerate](BDR/Enumerate.lean) encode the entry in $k$ slots and an
initial bit.

For [completeness](BDR/Completeness.lean), suppose some valid
labeling has a witness graph of pathwidth at most $k$. In a path
decomposition, each vertex appears in consecutive bags, each edge
has both ends in a common bag, and every bag has size at most $k+1$.
Introduce vertices in order of first appearance. Just before the
next introduction, all processed vertices with an unprocessed
neighbor must still be in the bag where the next vertex first
appears. There is room for at most $k$ of them. This order gives an
accepting run. The table tries all possible updates, so it needs
neither the labeling nor the decomposition as input.

## From width to an ordered grid

It suffices to find **one** narrow witness for each realizable
input. Among all feasible splits, [NoGrid](BDR/NoGrid.lean) chooses
one maximizing the sum, over thresholds $1,\ldots,n$, of the absolute
difference between the two sides' counts of degrees at least the
threshold. We will construct a witness for this split. If it were
too wide, we could increase the sum.

For this proof, view the passing comparisons $(x,y)$ as points in
a square grid. [RankChoice](BDR/RankChoice.lean) and
[Staircase](BDR/Staircase.lean) construct a path of passing points
from $(n,0)$ to $(0,n)$, moving left or up. It continues in the
current direction as long as it can. Its turns and endpoints are
called **contacts**. We can choose the cutoffs in nonincreasing
order so that for each cutoff used, the ranks that use it form an
interval with a representative at a contact
([Flanks](BDR/Flanks.lean)). Thus we can first bound the width
using only contacts and later restore the other comparisons.

There is a grade $t$ between the two coordinates of every contact.
Set $t$ aside. [Turns](BDR/Turns.lean) orders grades above $t$ from
largest to smallest and grades below $t$ from smallest to largest.
The remaining contacts fall into two families according to which
coordinate is high. Within each family their endpoints appear in
the same order on the two paths. [Rows](BDR/Rows.lean) and
[TimeOrder](BDR/TimeOrder.lean) arrange copies of the endpoints in
alternating rows and order the contacts consistently along each row.

Consider a band of $H+2$ rows. Call a group of consecutive contacts
complete if every two neighboring rows in the band are joined by
at least one contact in the group.
[Groups](BDR/Groups.lean) gives two possibilities.

* If no band has $3q+2$ successive complete groups, partition the
  contacts greedily, starting a new group as soon as the current
  one becomes complete. Until its last contact each group leaves
  a gap between two neighboring rows. [Sweep](BDR/Sweep.lean) uses
  these gaps to build a decomposition with bags of size $O(Hq)$.
* Otherwise [Tracks](BDR/Tracks.lean) keeps the middle $H$ rows and
  selects every third group. This gives $q$ ordered tracks. Each
  track consists of one interval per row, with contacts joining
  successive intervals. The intervals of different tracks are
  disjoint and occur in the same order on every row.

This second grid describes **which labels must meet**. The earlier
grid described **which numerical comparisons pass**. The link between
them is [GridSupply](BDR/GridSupply.lean). The turns force enough
degree occurrences on the appropriate sides to make swaps, and
determine which side has the larger count in each relevant range
of thresholds.

## Why two rows give the square root

Consider swapping two occurrences on opposite sides. If their
degrees differ by $g>0$, one side gains $g$ and the other loses
$g$. A second set of swaps in the opposite direction must restore
balance. It must also leave every required comparison valid.

A **window** in one row spans a consecutive set of tracks.
[OrderedGrid](BDR/OrderedGrid.lean) finds two windows in adjacent
rows, separated in track order, in which we can earn the same
positive gain. Here is where the square root enters. Write
$L=\lfloor\log_2 n\rfloor$ and assume $n\ge 2$.

1. Choose a factor $K\ge 2$ and a depth $D$ with $K^D>n^2$. In a band of
   four rows, multiply the spans of the current window in the two
   middle rows. The product is a positive integer at most $n^2$.
   If a supply test fails, we can pass to a smaller window, possibly
   shifting the band by one row, and decrease the product by a factor
   greater than $K$. Hence there cannot be $D$ consecutive failures.
2. The two possible subwindows at each step cost $O(2^D)$ tracks
   per starting window. Group the successes by the pair of rows
   and by the two spans rounded down to powers of two. With
   $4K(2D+4)(L+1)^2$ starting windows, one group has at least $4K$
   successes. The earlier half supplies swaps in one row and the
   later half in the other. [TokenWindows](BDR/TokenWindows.lean)
   keeps repeated degrees distinct. [EqualSums](BDR/EqualSums.lean) selects nonempty
   collections of swaps of equal total gain from the two lists.
3. The main factors in the track count are $K$ and $2^D$.
   Increasing $K$ makes the descent shorter but requires more
   starting windows. [Bounds](BDR/Bounds.lean) chooses $\log_2 K$
   and $D$ both of order $\sqrt L$. The number of rows is $2D+4$,
   so the width bound is $2^{O(\sqrt L)}$.

Why do the swaps work? Suppose their common gain is $g$. Balance
is restored. Write $F(z)$ for the change in $E_S(z)$. Since every
occurrence stays in the input, the change in $E_R(z)$ is $-F(z)$.
Thus the left side of the rank test changes by $F(x)-F(y)$.
[Exchange](BDR/Exchange.lean) uses the order of the windows and
two corners of the path to prove $F(x)\le F(y)$ along the entire
path. All tests still pass, while the quantity we maximized
increases by $4g$. This is the contradiction in
[NoGrid](BDR/NoGrid.lean).

[Structure](BDR/Structure.lean) handles both orientations of the
tracks. [Lift](BDR/Lift.lean) reunites copies of a grade and restores
omitted grades. [Stretch](BDR/Stretch.lean) extends each representative
comparison to the ranks sharing its cutoff. The result is
[`bounded_certificate`](BDR/Certificate.lean).
[`table_decision_iff`](BDR/TableBound.lean) now gives the decision
criterion at the stated capacity.

## Why blocks give the cube root

A block is an interval of consecutive grades. To improve the running
time we need to limit the choices within a block and prove a better
width bound between blocks. The same small configuration helps
with both tasks.

### Which allocations do we keep?

A **packet** is a nonempty sequence of pairs of occurrences, one
from each side per pair. The degrees within a pair differ. Both
degrees in one pair are smaller than both in the next pair. Over
the whole sequence the two sides have the same degree sum.
Call a packet small if it has at most $4\lceil\log_2(n+2)\rceil$ pairs.

Within a block the search keeps only allocations with no small packet.
For equal degrees it assigns an initial segment of the copies, in
input order, to $S$. This removes redundant choices.
[PacketList](BDR/PacketList.lean) calls these allocations `Listed`.

Why is the list short? If a set of occurrences admits all assignments
to the two sides among the listed allocations, its degrees are
distinct. Pair them in increasing order. With as many pairs as the
packet limit, there are more ways to choose one member of each pair
than possible sums. Two choices agree in sum. Cancel their common
members and assign the remaining choices to opposite sides. This
forces a forbidden small packet. The Sauer–Shelah bound now limits
the list to $n^{32(L+1)}$ allocations. The same argument applies
after every prefix of the input occurrences.

### How does a block answer a comparison?

The search tries each possible number of blocks, from $1$ to $n+1$.
The [block labels](BDR/BlockData.lean) give the endpoints, so the
search can check the partition locally. A label includes the listed
allocation and the count and excess contributed by degrees above
the block. [BlockProfile](BDR/BlockProfile.lean) recovers these
quantities at every grade inside it.

A block of ranks requests a range of cutoff blocks. For each rank
$y$ it suffices to minimize $xy+E_S(x)$ over the requested range.
The change on increasing $x$ by one is $y$ minus the number of
degrees in $S$ strictly above $x$. These changes are nondecreasing,
so it suffices to compare $x$ with its neighbors in the range
to certify a minimum. [BlockMaximum](BDR/BlockMaximum.lean) proves this
criterion. [BlockTests](BDR/BlockTests.lean) checks the rank test
at every such minimum. [BlockSound](BDR/BlockSound.lean) and
[BlockComplete](BDR/BlockComplete.lean) connect the checks to the
original certificate.

### How do the blocks help the exchange?

For the existence proof, choose a [canonical maximizing split](BDR/Canonical.lean).
Keep the separating grade $t$ in a block of its own. On each side,
take the longest remaining initial interval containing no small packet
and repeat ([BlockPartition](BDR/BlockPartition.lean)).
Every block is allowed. Yet joining any two neighboring blocks away
from the separator exposes a small packet, since otherwise the first
block could have been extended.

This is the extra information obtained by grouping grades. If we
find $H$ rows and $4(q+2)$ tracks after
[contracting the blocks](BDR/Contracted.lean),
[BlockTracks](BDR/BlockTracks.lean) produces a **marked grid** with
$H$ rows and $q$ marks per row. [MarkedRows](BDR/MarkedRows.lean)
places a packet between consecutive marks.
[MarkedSupply](BDR/MarkedSupply.lean) provides the occurrences for
swaps. Packets allow corrections of either sign, so a window can
balance its gain against several windows in neighboring rows.
[NoExchange](BDR/NoExchange.lean) proves that such an exchange
preserves the comparisons and improves the maximizing split,
again a contradiction.

The gain in the exponent can now be read off from the two grid
lemmas. For $H=T^5+2$ and $q=2^{3000T}$, the
[two-row proof](BDR/GridTwoRows.lean) works for $L\le T^2$ and
$T\ge 3$. [Lemma A.3](Appendix.md#the-balanced-exchange-lemma)
allows $a(L+1)\le T^3$ for a fixed positive integer $a$ and all
sufficiently large $T$. Thus one can take

$$
r=\lfloor\sqrt[3]{L}\rfloor,\qquad T=C(r+1)
$$

with one constant $C$ for all inputs. The sweep costs $O(Hq)$ in
width, and [RangeWidth](BDR/RangeWidth.lean) enlarges bag sizes by
at most a factor of four to cover the requested ranges.
[BlockFits](BDR/BlockFits.lean) and [SharpBudget](BDR/SharpBudget.lean)
give a capacity $k$ with $k+1\le 2^{3005T+16}$.
[`uniform_decision`](BDR/BlockDecision.lean) concludes the proof
of correctness. Neither machine has to find a maximizing split,
extract a grid or perform an exchange.

## How Lean counts the steps

A successful run of the table describes one sequence of choices.
To decide deterministically whether such a run exists, the machine
scans the original list of candidate entries in each round and keeps
those with a predecessor in the previous round. Thus no round is
longer than the original list
([TMTable](BDR/TMTable.lean)). The proof counts unsuccessful trials
and repeated representations as well.

### Counting candidate entries

For the grade search each of the $k$ slots is empty or stores a
grade, its label and a bit. Hence the number of codes is

$$
2\bigl(1+2(n+1)^3(n^2+1)\bigr)^k.
$$

[TableBound](BDR/TableBound.lean) bounds the number of ordered pairs
of codes, allowing polynomial work per pair. With
$k=2^{O(\sqrt L)}$, this gives $n^{O(k+1)}=2^{2^{O(\sqrt L)}}$.
[TMGradeCapacity](BDR/TMGradeCapacity.lean) computes the capacity
and [TMGradeTests](BDR/TMGradeTests.lean) implements the label tests.

For the block search we must pay for generating the labels.

* [TMAllocations](BDR/TMAllocations.lean) extends each partial
  allocation by trying both sides for the next occurrence. Restricting
  a listed allocation to a prefix preserves the two conditions for
  being listed, so rejecting an extension cannot eliminate a valid
  completion. [TMAllocationLists](BDR/TMAllocationLists.lean) proves
  that the lists have no duplicates.
* [TMSubsets](BDR/TMSubsets.lean) and [TMPacket](BDR/TMPacket.lean)
  test all choices of the active pairs of a small packet.
  [TMBlockLabels](BDR/TMBlockLabels.lean) adds the other fields.
  [BlockLabel](BDR/BlockLabel.lean) bounds the number of labels by
  $n^{64(L+1)}$. [TMProfiles](BDR/TMProfiles.lean) and
  [TMBlockTests](BDR/TMBlockTests.lean) implement the comparisons.

Let $M_m$ count the codes for a table with $m+1$ blocks, including
codes that fail to decode. For fixed integers $C,p\ge 0$,
[`all_codes_bound`](BDR/BlockCount.lean) gives a single $B$ with

$$
\left(\sum_{m=0}^n M_m^2\right)n^{p(L+1)}\le 2^{2^{Br}}.
$$

[TMSharpCapacity](BDR/TMSharpCapacity.lean) takes $p=32$ to cover
the intermediate allocation lists. To see why the larger labels
are affordable, take the logarithm of the left side. By the
[slot count](BDR/SharpCodes.lean), it is
$O((k+1)(L+1)^2)$. Since $k+1\le 2^{O(r)}$ and $L+1\le(r+1)^3$,
this is still $2^{O(r)}$.

### From tables to machines

[TMEntries](BDR/TMEntries.lean) reconstructs entries from codes and
[TMUpdates](BDR/TMUpdates.lean) checks the transitions.
[TMPoly](BDR/TMPoly.lean) and [TMLoop](BDR/TMLoop.lean) bound the
number of steps and the lengths of intermediate words by a fixed
polynomial in the budget above. [TMProgram](BDR/TMProgram.lean),
[TMInstruction](BDR/TMInstruction.lean) and
[TMCompiler](BDR/TMCompiler.lean) implement each primitive action or
guard in one TM2 step, with four working stacks and a fifth for the
answer bit.

[TMScan](BDR/TMScan.lean) and [TMWrapper](BDR/TMWrapper.lean) count
the symbols and separators. When the input has more than $n(n+1)$
symbols, some degree must be out of range. For shorter inputs
[TMInput](BDR/TMInput.lean) caps decoded degrees at $n$.
[TMDecision](BDR/TMDecision.lean) covers the small inputs, includes
the initial scan and final output, and absorbs the fixed polynomial
overhead by enlarging the constant in the exponent.
[TMCorollaries](BDR/TMCorollaries.lean) specializes these bounds
to $n\ge 2$ with all degrees below $n$.
