# Bipartite degree realization

Given $n$ nonnegative integers, is there a simple bipartite graph on
$n$ vertices with those degrees? The bipartition is unknown.

The [Lean project](lean-proofs/README.md) verifies four results on finite
deterministic Mathlib TM2 machines. The upper bounds concern decision.

| Result | Lean statement | Guarantee |
| --- | --- | --- |
| [Theorem 1.2](lean-proofs/Theorem1_2.lean) | `BDR.theorem_1_2` | Decision in $2^{2^{O(\sqrt{\log n})}}$ steps |
| [Theorem 1.3](lean-proofs/Theorem1_3.lean) | `BDR.theorem_1_3` | Decision in $2^{2^{O((\log n)^{1/3})}}$ steps |
| [Theorem 1.4](lean-proofs/Theorem1_4.lean) | `BDR.theorem_1_4` | Matching lower bound under polynomial-size CNF-ETH, even on graphical inputs |
| [Lemma 1.5](lean-proofs/Lemma1_5.lean) | `BDR.lemma_1_5` | Unconditional reduction from CNF satisfiability in $2^{O((\log s)^3)}$ steps |

The displayed upper bounds apply for $n\ge 2$ and all degrees below $n$.
The [general statements](lean-proofs/BDR/TMStatement.lean) also allow
arbitrarily large degrees and include a linear term for reading the input.
The [upper bound guide](lean-proofs/UpperBounds.md) compares the two
algorithms and explains how Theorem 1.3 uses
[Lemma A.3 on balanced exchanges](lean-proofs/Appendix.md#the-balanced-exchange-lemma).

In Lemma 1.5, $s$ is the encoded formula length. The
[reduction](lean-proofs/LowerBound.md) accounts for writing every degree.
Under polynomial-size CNF-ETH, Theorem 1.4 matches Theorem 1.3 up to a
constant factor in the inner exponent.

See the [guide to checking the statements](lean-proofs/README.md#what-to-check-by-hand).
To verify all four results, run

```sh
cd lean-proofs
lake exe cache get
lake build
```
