# Erdős problem 338: equality of additive basis orders

This submission addresses the equality question only. It proposes a necessary and sufficient condition for the ordinary and restricted orders of every asymptotic additive basis of natural numbers to coincide. It does not claim the earlier existence or uniform-bound results as new or formally replay them.

For a basis of ordinary order h, mark x if fewer than h−1 positive offsets r satisfy x−r and x+r in A (allowing zero as an endpoint when it belongs to A). The criterion is that every sufficiently large integer has an ordinary representation using at most h terms in which no marked element repeats. The other elements may repeat. A repeated unmarked element can be replaced by a symmetric pair disjoint from the remaining at most h−2 terms. The pairs are mutually disjoint, and the replacement strictly increases the sum of squares while preserving the total and number of terms. Since that sum of squares is bounded, a maximal representation has all distinct terms.

This is an explicit condition in terms of midpoint incidences and ordinary representations with multiplicity restrictions only at marked elements. It is not a proof that every basis has equal orders. The manuscript's additional recursive counting representation, density statement, real-line construction and prescribed exceptions are not formalized in this package.

The precise Lean theorem is `Erdos338.erdos_338.variants.eq_order` with the official answer placeholder filled by `ArithmeticAnswer`. The four definitions of ordinary/restricted order and their existence predicates were independently checked by definitional equality against the existing Formal Conjectures checkout at commit 5f2098d5aa4410777edbbc2d49b5b8671eec7835. The imported bridge (included as DeepMindBridge.lean.txt and bridge.log) used those definitions without assuming any original conjecture proof; the bridge audit used only ordinary foundational axioms.

## Replay

Lean 4.36.0, Mathlib v4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

```sh
lake exe cache get
lake build Solution
lake env lean Solution.lean
```

Challenge.lean contains an intentional theorem-only proof hole; its definitions contain none. Solution.lean contains a complete proof of the identical theorem and definitions. Run the comparator using comparator.json. The registry review must still decide whether this criterion is mathematically satisfactory and novel; neither publication nor acceptance is claimed here.

AI-assisted discovery and formalization coordinated by Humza Anwar. Source problem: https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/338.lean
