# Reciprocal-Length Sums of Prime Closed Geodesics Diverge on Spheres, Closed 3-Manifolds, and Related Spaces

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v2
**Permanent record:** https://mathpreprints.org/OMXHQ.UEZGF
**Zenodo DOI (v2):** https://doi.org/10.5281/zenodo.25527775
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25447465
**Timestamp proofs:** https://github.com/david44hello/paper_closed-geodesic-reciprocal-lengths/tree/main/timestamps

## Abstract

For every smooth Riemannian or strongly convex reversible Finsler metric on any closed connected manifold of dimension at least two with finite fundamental group, the sum of reciprocal lengths of geometrically distinct prime closed geodesics diverges. The result also holds on every closed surface and every closed three-manifold. Iterations and orientation reversals count only once, with no genericity, pinching or nondegeneracy hypothesis. Thus for each positive $`\epsilon`$ the number of closed geodesic images of length at most $`L`$ exceeds $`L/(\log L)^{1+\epsilon}`$ for arbitrarily large $`L`$. This strengthens the recent infinitude theorems on Riemannian spheres and simply connected manifolds and settles the reversible Finsler infinitude problem for finite fundamental groups. We prove a positive density refinement of the Vigué-Poirrier–Sullivan theorem for several cohomology generators. In the one-generator case, a sparse length spectrum would force stabilization at typical cuts under prime iteration. We use circle localization in dimensions at least four and a degree by degree estimate of the reflection defect to treat the three-sphere where the reversal traces cancel.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_closed-geodesic-reciprocal-lengths/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 6 checked statements (Theorem 1.1, its Riemannian case, equation (1), the counting statement of the abstract, the existence of infinitely many prime closed geodesics, and Lemma 3.1) are proved from textbook facts and cited results (including two results of an earlier paper by the same author, "Reversible Finsler metrics guarantee infinitely many closed geodesics on projective spaces and exotic spheres" (Hexagon 2612.01952v1), and several other results that are also argued in this paper) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Proposition 2.1 is not formalized in full: Lean has the bound 3(n-1) in place of n, which is enough for Theorem 1.1.

## Repository Contents

- `paper/closed_geodesic_reciprocal_lengths_v2.pdf` — Compiled preprint (15 pages, US Letter)
- `paper/closed_geodesic_reciprocal_lengths_v2.tex` — Self-contained LaTeX source (`amsart`)
- `lean/` — Machine-checked Lean 4 proof tree (Apache-2.0 licensed, see `LICENSE`)
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_closed-geodesic-reciprocal-lengths/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 10:42:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980916** (`2026-12-20 11:30:40 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_closed-geodesic-reciprocal-lengths/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_closed-geodesic-reciprocal-lengths/tree/main/timestamps/v2/SHA256SUMS.txt) (169 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 13:31:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981179** (`2026-12-22 13:37:23 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

## Rights

The manuscript (`paper/`) is All rights reserved. The Lean 4 formalization (`lean/`) is licensed under the Apache License, Version 2.0 (see `LICENSE`).
