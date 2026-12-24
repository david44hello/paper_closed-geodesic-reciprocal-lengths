<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_closed-geodesic-reciprocal-lengths/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Reciprocal-length sums of prime closed geodesics

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_closed-geodesic-reciprocal-lengths).

**What is proved, given the inputs of the next paragraph.** Let N be a closed connected smooth manifold of dimension at least 2. If its fundamental group is finite, or if the dimension is at most 3, then for every smooth strongly convex reversible Finsler metric on N the sum of 1/length over the geometrically distinct prime closed geodesics is infinite. The statement is about actual manifolds, metrics and geodesics. The Riemannian case, equation (1), the counting sentence of the abstract, the existence of infinitely many prime closed geodesics, and Lemma 3.1 are also proved.

**What is assumed.** The proof uses named results of other authors, two results of an earlier paper of the same author, and textbook facts that Mathlib does not contain. They are explicit hypotheses of the theorems. [WHAT_TO_READ.md](WHAT_TO_READ.md) lists every one of them with its source and says where the Lean statement and the source differ. It also says which part of Proposition 2.1 is not formalized. No axiom is added: Lean reports only `propext`, `Classical.choice` and `Quot.sound`.

## How to verify

Install [elan](https://github.com/leanprover/elan) and run in this folder:

```bash
./scripts/check.sh
```

The command checks the statement files against their checksums, looks for forbidden constructions, builds everything, and ends with:

```text
Checked 6 theorems against the three permitted axioms.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See LICENSE.
