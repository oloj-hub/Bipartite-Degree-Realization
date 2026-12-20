# Bipartite degree realization

Given $n$ nonnegative integers, is there a simple bipartite graph on
$n$ vertices with those degrees? The bipartition is unknown.

The [Lean project](lean-proofs/README.md) proves the decision parts
of both theorems using finite Mathlib TM2 machines. On inputs with
all degrees below $n$, the time bounds are

* $2^{2^{O(\sqrt{\log n})}}$ for [Theorem 1](lean-proofs/Theorem1.lean),
* $2^{2^{O((\log n)^{1/3})}}$ for [Theorem 1a](lean-proofs/Theorem1a.lean).

[The general statements](lean-proofs/BDR/TMStatement.lean) also cover
arbitrarily large degrees and allow linear time in the input length
in addition to these bounds. The proofs include the
[balanced exchange lemma](lean-proofs/Appendix.md#the-balanced-exchange-lemma).

See the [paper](paper/Bipartite%20degree%20realization%20complexity.pdf)
and the [guide to checking the statements](lean-proofs/README.md#what-to-check-by-hand).
To verify both results, run

```sh
cd lean-proofs
lake exe cache get
lake build
```
