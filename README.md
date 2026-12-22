# Reciprocal-Length Sums of Prime Closed Geodesics Diverge on Spheres, Closed 3-Manifolds, and Related Spaces

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

- **Master record & proofs (MathPreprints):** https://mathpreprints.org/OMXHQ.UEZGF
- **Current public version:** v3 (December 22, 2026; original v1: December 20, 2026)
- **Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25447465
- **Zenodo v3 DOI:** https://doi.org/10.5281/zenodo.25544757
- **Cryptographic timestamp proofs:** https://github.com/david44hello/paper_closed-geodesic-reciprocal-lengths/tree/main/timestamps

[Read the `v3` paper](paper/closed_geodesic_reciprocal_lengths_v3.pdf) · [`v3` LaTeX source](paper/closed_geodesic_reciprocal_lengths_v3.tex)

## Abstract

For every smooth Riemannian or strongly convex reversible Finsler metric on a closed connected manifold of dimension at least two with finite fundamental group, we prove that the sum of the reciprocal lengths of the geometrically distinct prime closed geodesics diverges. The same holds on every closed surface and every closed three-manifold. Iterates and reversed geodesics are not counted again, and we assume no genericity, pinching or nondegeneracy. Hence for each epsilon > 0 the number of closed geodesic images of length at most L exceeds L/(log L)^(1+epsilon) for arbitrarily large L. This strengthens the recent infinitude theorems for Riemannian metrics on spheres and on simply connected manifolds, and it settles the infinitude problem for reversible Finsler metrics when the fundamental group is finite. The proof combines a positive density refinement of the Vigué-Poirrier–Sullivan theorem, a comparison of length levels under prime iteration, and a reflection argument on the three-sphere.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_closed-geodesic-reciprocal-lengths/tree/v3/lean (checked with lake comparator using nanoda 0.4.32). All 6 checked statements (Theorem 1.1, its Riemannian case, equation (1), the counting statement of the abstract, the existence of infinitely many prime closed geodesics, and Lemma 3.1) are proved conditionally from explicit hypotheses—textbook facts and cited results, including two results from our earlier paper ("Reversible Finsler metrics guarantee infinitely many closed geodesics on projective spaces and exotic spheres", Hexagon 2612.01952) and several cited results also proved in this paper—passed as theorem inputs rather than proved in Lean (no custom Lean axioms are declared). Proposition 2.1 is not formalized in full: Lean has 3(n-1) in place of n in part (e) and degrees up to I+2n-1 in part (d), which is enough for Theorem 1.1. Corollary 1.2 and Remark 3.4 are not formalized in Lean.


## Contents

- `paper/closed_geodesic_reciprocal_lengths_v3.pdf` — Preprint PDF (`v3`, 27 pages; MD5 `19f76a1addcc981daaab8b0085600168`)
- `paper/closed_geodesic_reciprocal_lengths_v3.tex` — Standalone LaTeX source (`v3`; MD5 `682b9e1b641f36080aab3f7f69fde405`)
- `paper/` also keeps the files of versions 1 and 2.
- `lean/` — Lean 4 formalization
- `CITATION.cff` — Citation metadata
- `SHA256SUMS` — SHA-256 checksums (excluding `timestamps/`)

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-22 21:51:42 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981232** (`2026-12-22 21:54:25 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

## Rights

The manuscript (`paper/`) is All rights reserved. The Lean 4 formalization (`lean/`) is licensed under the Apache License, Version 2.0 (see `LICENSE`).
