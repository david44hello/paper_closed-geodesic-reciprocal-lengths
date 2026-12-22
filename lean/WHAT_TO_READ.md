# What to read

This guide says what is proved in this folder, what is assumed, where the Lean text differs from the paper, and how to check it.

**In one paragraph.** `RecipLen/Paper/Statements.lean` states the main theorem for actual closed manifolds, actual smooth strongly convex reversible Finsler metrics and their actual closed geodesics. It is proved from named results of other authors, two results of an earlier paper of the same author, and textbook facts that Mathlib does not contain. These inputs are hypotheses of the theorem, collected in eleven lists. Section 3 names every one of them with its source. The theorem is therefore not free of assumptions: it is as good as these inputs. No `axiom` is declared, and Lean reports only its three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

**What this formalization does not do.**

1. It does not prove its inputs. The theorem takes printed results of others and textbook facts as hypotheses. Several of them are also argued in the paper itself. The table in Section 3.1 marks these with "yes" in the column "Also argued"; Section 3.3 says where the paper gives a textbook fact a sentence of its own.
2. Two inputs come from an earlier paper of the same author (Section 3.2).
3. Proposition 2.1 is not formalized in full. Lean has 3(n − 1) where the paper has n, in the bound for the index of a geodesic that is traversed twice as often. Lean also has the degrees I to I + 2n − 1 for the local groups, where the paper has I to I + ν with the nullity ν. Theorem 1.1 does not need more (Section 4).
4. Corollary 1.2 and Remark 3.4 are not formalized (Section 4).

For the two-sphere and for three-manifolds with infinite fundamental group the published inputs are lower bounds for the counting function P(L) itself, and Theorem 1.1 is a short consequence, as in the paper.

## 1. The statements

All are in `RecipLen/Paper/Statements.lean`.

| Claim of the paper | Lean theorem | Takes |
| --- | --- | --- |
| Theorem 1.1: the sum of the reciprocal lengths diverges on every closed connected smooth manifold of dimension at least 2 whose fundamental group is finite or whose dimension is at most 3 | `theorem_1_1` | all eleven lists |
| Theorem 1.1 for a smooth Riemannian metric | `theorem_1_1_riemannian` | all eleven lists |
| Equation (1): for every ε > 0 the upper limit of P(L) (log L)^(1+ε) / L is infinite | `equation_1` | all eleven lists |
| Abstract: for every ε > 0, P(L) exceeds L / (log L)^(1+ε) for arbitrarily large L | `abstract_count` | all eleven lists |
| Abstract: there are infinitely many geometrically distinct prime closed geodesics | `infinitely_many` | all eleven lists |
| Lemma 3.1, the positive density refinement for several cohomology generators | `many_betti_numbers` | `RationalCore`, `TopologyCore` |

Rows 2 to 5 are for the manifolds of Theorem 1.1. Lemma 3.1 is for closed simply connected manifolds whose rational cohomology ring needs at least two generators. Equation (1) and the counting sentence are statements about a sequence of lengths L. They do not say that the bound holds for every large L.

## 2. The objects

- `FinslerMetric` (`RecipLen/Finsler.lean`): a norm on every tangent space that is smooth and positive off the zero section, homogeneous with `|c|` (so reversible), and strongly convex.
- `IsUnitGeodesic`: a curve on the whole line with unit speed that realizes the distance near every time.
- `PrimeClosedGeodesic`: a periodic unit speed geodesic with its least positive period as length.
- `primeImages`: the set of images of the prime closed geodesics. Each image counts once, so iterates, reversed curves and shifted starting points add nothing.
- `reciprocalSum`: the sum of 1/length over `primeImages`, with values in [0, ∞]. `primeCount L` is the number of images of length at most `L`, possibly infinite.
- `LoopSpace` (`RecipLen/LoopSpace.lean`): the loops of finite energy, with the topology of uniform convergence together with convergence of the energy. `sublevel a` is the set of loops of energy less than `a²`.
- Equation (1) and the counting sentence use only large L, where `log L` is positive. The sums and upper limits are taken in [0, ∞], where they always exist. The second derivative in the definition of strong convexity is taken at nonzero vectors, where the metric is smooth. The second derivative of the energy is taken along smooth variations of a closed geodesic, whose speed is not zero.
- Homology is relative singular homology from Mathlib. Cohomology with a field of coefficients is its dual. The Borel spaces are built with the space of round circles in a Hilbert space.

## 3. The inputs

"Also argued" says whether the paper gives its own argument for the same point. The arguments for Proposition 2.1 are in Appendix A of the paper, the one for Lemma 3.2 in Appendix B. "Lean and the source" says how the Lean statement differs from the statement of the source, where we know of a difference.

Six inputs ask for less than their source provides: `PolygonModel`, `GysinData`, `CyclicData`, `KunnethData`, `ThomData` and `GoodCover`. The source constructs a geometric object. Lean asks only for some object with the properties that the proof uses. The comments in the files describe the construction of the source and say what is not required:

- `PolygonModel`: for every finite level and every m ≥ 1, a finite-dimensional smooth manifold of loops with a smooth rotation by 1/m, and a deformation into it that commutes with this rotation and does not raise the energy. That its points are broken geodesics is not required.
- `GysinData`, `CyclicData`, `KunnethData`: linear maps with the naturality, the signs, the exact sequences and the direct sums that are written in the fields. That they are products with the Euler class or with the class s, the integration over the fibre, or the normalized coefficients is not required.
- `ThomData`: two open sets and a cocycle. The fields state the homology of the slices, that one slice is simply connected, and that the cocycle has the value 1 on a generator. That the sets are a tube and the complement of a tube, and the slice a disk, is not required.
- `GoodCover`: a finite open cover. In every nonempty intersection, paths of bounded length lead from one fixed point to every point, stay inside, and depend continuously on the end point. That the sets are strongly convex and the paths minimal geodesics is not required.

Short names in the comments of the Lean files:

- [CDZ]: Z. Chen, S. Deng and H. Zhang, *Infinitely many closed geodesics on manifolds with finite fundamental group*, arXiv 2612.19995v1.
- [CROSS]: Z. Chen, S. Deng and H. Zhang, *Infinitely many closed geodesic images on simply connected compact rank-one symmetric spaces*, arXiv 2610.21054v2.
- [Goel]: D. Goel, *Reversible Finsler metrics guarantee infinitely many closed geodesics on projective spaces and exotic spheres*, Hexagon 2612.01952v1.
- [HV]: S. Halperin and M. Vigué-Poirrier, *The homology of a free loop space*, Pacific J. Math. 147 (1991), 311–324.

### 3.1 Results of other authors

| Input | Source | Used in | Also argued | Lean and the source |
| --- | --- | --- | --- | --- |
| `albach` | Albach, Theorem 1.1 | Section 6 | no | a consequence of the printed lower limit. If the source counts the two directions of a geodesic separately, P(L) changes by a factor of at most two, which δ absorbs |
| `rademacher_taimanov` | Rademacher and Taimanov, Theorem 2 | Section 6 | no | the same factor of at most two is absorbed by the constant c |
| `poincare3` | the three-dimensional Poincaré theorem (Perelman), smooth form | Section 6 | no | same |
| `FreeLoopModel` | Vigué-Poirrier and Sullivan, p. 637 | Lemma 3.1 | no | stated for closed simply connected manifolds |
| `SingleClassIff` | Halperin and Vigué-Poirrier, Lemma 4.1 | Lemma 3.1 | no | same |
| `PrintedGromov` | Gromov's theorem as printed by Heistercamp, arXiv 1105.3886v1, Appendix C, Theorem 7 | Lemma 3.2 | yes, Lemma 3.2 | same; Lemma 3.2 is then derived for every field |
| `NoCriticalLevel` | Rademacher, Habilitationsschrift 1992, Section 6.1 | Proposition 2.1 | yes, Proposition 2.1 | the retraction by the flow is written out as a homotopy that fixes the lower level |
| `CrossingHomotopy` | Bangert and Long, arXiv 0709.1243v2, proof of Proposition 3.13 with (3.7) | Proposition 2.1 | yes, Proposition 2.1 | because the homotopy follows a flow, Lean writes out that it starts at the identity and fixes the critical circles. See also the remark below the table |
| `PrintedPolygonModel` | Bangert and Long, (3.7) and the text around it; Rademacher, Section 6.2 | Proposition 2.1, localization | yes, Proposition 2.1 | Lean adds that the rotation acts smoothly; it only shifts the vertices. Otherwise Lean asks for less, see above |
| `MeanIndexBound` | Rademacher, Theorem 4.6, p. 31, for Finsler metrics p. 42 | Proposition 2.1 | yes, Proposition 2.1 | the outer inequality; the indices are finite |
| `MeanFrequencyBound` | Hingston and Rademacher, arXiv 1105.0783v2, Lemma 9.1 (b) | Proposition 2.1 | yes, Proposition 2.1 | the library has no flag curvature. Lean asks for the resulting bound with one constant for the whole metric. The constant exists because the manifold is compact |
| `IndexMonotone` | De Philippis, Marini, Mazzucchelli and Suhr, arXiv 2002.00415v2, Lemma 4.1 (iv) | Proposition 2.1 | yes, Proposition 2.1 | same |
| `NullityOfIterates` | Rademacher, Theorem 4.1, pp. 24–25, for Finsler metrics p. 42; compare De Philippis et al., p. 31 | Proposition 2.1 | yes, Proposition 2.1 | the nullity may or may not count the direction of the circle; this changes N(1) by one |
| `PointRanks` | Gromoll and Meyer; Lu, arXiv 1411.3209v2, p. 10, and arXiv 1212.2078v7, Theorem 1.10 | Proposition 2.1 | yes, Proposition 2.1 | Lean asks for numbers with four printed properties of the ranks of these local groups. The local groups themselves are not constructed. The first property, finite rank, is quoted by Bangert and Long for rational coefficients and used here for every field |
| `LoopHomologyOneGenerator` | Chen, Deng and Zhang, arXiv 2612.19995v1, Lemma 4.1 with (4.1), (4.2) | Lemma 4.1 | no | one integral chain gives the generator modulo every prime outside a finite set. In the source, p. 21, it is an integral cycle. Lean uses the based loops of finite energy; they have the homology of all continuous based loops, by Klingenberg, Theorem 1.2.10, and Milnor, *Morse Theory*, Theorem 17.1 |
| `WholeSpaceFacts` | Chen, Deng and Zhang, arXiv 2612.19995v1, Proposition 3.1 | Proposition 4.4 | no | for the loop space of finite energy of a Finsler metric, `LoopSpace` |
| `GysinData`, `CyclicData`, `KunnethData` | Chen, Deng and Zhang, (2.1), (2.2), (2.3) | Lemmas 4.2, 4.3 | `CyclicData`: yes, Section 4.2 | naturality is written out. Otherwise Lean asks for less, see above |
| `CrossSphereDecomposition` | Chen, Deng and Zhang, arXiv 2610.21054v2, Proposition 4.1 for the three-sphere, with (4.2) to (4.5) | Section 5 | no | for the actual characteristic classes, for the loop space of finite energy of a Finsler metric, and for every manifold diffeomorphic to the three-sphere |

**Remark on `CrossingHomotopy`.** The proof of Proposition 3.13 of Bangert and Long uses their Lemma 3.5. Asselle and Mazzucchelli (arXiv 1707.00257v2, footnote on p. 8) note a minor inaccuracy in the proof of that lemma. Their repair is written for Riemannian metrics. For every Finsler metric we argue as follows. Take a point of the slice transverse to the critical circle, rotate the loop a little and replace it by its polygon. This curve has one-sided derivatives, and the energy does not rise along it. So a convex combination of the two derivatives lies in the kernel of the derivative of the energy, and it is transverse to the slice. If the derivative of the energy also vanishes along the slice, the point is a critical point, so it lies on the critical circle. The comment at `CrossingHomotopy` in `RecipLen/LoopCross/Homotopy.lean` has this argument in symbols. It is not formalized.

### 3.2 Results of an earlier paper of the same author

These come from D. Goel, *Reversible Finsler metrics guarantee infinitely many closed geodesics on projective spaces and exotic spheres*, Hexagon 2612.01952. They are not results of others. The first two are hypotheses of the theorem. The third is a translation: it is needed to read the printed theorems on the free loop space in the topology that Lean uses.

| Input | Place | Used in | Lean and the source |
| --- | --- | --- | --- |
| `GoelResonance` | Proposition 3.3 | Section 5 | joined with a second printed fact: spheres satisfy the algebraic hypotheses of the proposition, by Chen, Deng and Zhang, arXiv 2610.21054v2, (2.8) to (2.10) and Proposition 2.11 |
| `SmallSublevels` | Proposition 4.4 (2) | Proposition 2.1 | without the equivariance |
| topology of `LoopSpace` | Corollary 2.2 | everywhere | uniform convergence together with convergence of the energy is strong H¹ convergence; the converse is standard |

### 3.3 Textbook facts that Mathlib does not contain

A theorem number is given only where it was compared with the book or with a paper that quotes the book. The numbers in Hatcher's *Algebraic Topology* are those of the 2015 reprint and of the online version.

| Input | Statement | Book |
| --- | --- | --- |
| `UniqueContinuation` | two unit speed geodesics that agree near one time agree always | uniqueness for the geodesic equation |
| `DistInducesTopology` | the Finsler distance induces the topology of the manifold | textbooks on Finsler geometry |
| `universal_cover` | the universal covering with the lifted metric; it is finite when the fundamental group is | covering theory |
| `surface2`, `SurfaceCover` | the simply connected closed surface is the sphere; a closed surface with infinite fundamental group has a finite covering whose group maps onto ℤ² | classification of surfaces |
| `CloseLoopsHomotopic` | uniformly close loops in a closed manifold are freely homotopic | elementary; the paper calls it short interpolation |
| `ExistsMinimalModel`, `ModelComputesCohomology` | the minimal Sullivan model exists and computes the rational cohomology ring | Félix, Halperin and Thomas, Proposition 12.2, Section 10 |
| `LoopComparison` | loops of finite energy and continuous loops have the same rational homology | Klingenberg, Theorem 1.2.10; Milnor, *Morse Theory*, Theorem 17.1; the paper gives it one sentence in Lemma 3.1 |
| `HomotopyInvariance`, `SmallSimplices` | homotopic maps of pairs agree in homology; small simplices compute homology | Hatcher, Propositions 2.19 and 2.21 |
| `ManifoldHomologyAbove`, `TopHomologyClass` | no homology above the dimension; a closed simply connected manifold is orientable | Hatcher, Theorem 3.26, Propositions 3.25 and 3.29 |
| `ManifoldCompactImage` | the image of the homology of a compact subset in the homology of an open neighbourhood has finite rank, and it is zero in high degrees | consequence of Hatcher, Corollary A.9: compact manifolds are Euclidean neighbourhood retracts |
| `CrossProduct`, `Kunneth` | the homology cross product with its product formulas; the Künneth theorem over a field | Dold, *Lectures on Algebraic Topology*, VI.12 and Chapter VII; Hatcher, Theorem 3B.6 and Corollary 3B.7 |
| `SerreVanishing` | a vanishing consequence of the Serre spectral sequence; stated for maps with a weaker lifting property than a Serre fibration, and the comment at `HasWeakLifting` in `RecipLen/Cuts/Inputs2.lean` explains why this is enough | Hatcher, *Spectral Sequences* (Chapter 5 of *Algebraic Topology*, online); McCleary, Theorem 5.1 |
| `ThomClass` | the Thom class of the graph of a diffeomorphism near the identity; Lean asks for less, see the beginning of Section 3 | Milnor and Stasheff; Bredon, *Topology and Geometry*, VI.11; the construction is printed by Chen, Deng and Zhang, arXiv 2612.19995v1, p. 16 |
| `BorelComparison` | an equivariant map that is an isomorphism in homology is one in Borel homology, for a finite group | Brown, *Cohomology of Groups*, VII.5 |
| `FixedSetTube` | the fixed set of a smooth action of a finite group has an invariant tube; used as a retraction | Bredon, *Introduction to Compact Transformation Groups*, VI, Theorem 2.2; Kawakubo |
| `UniqueShortGeodesics` | nearby points are joined by exactly one shortest path of constant speed, and it depends continuously on the end points | Bao, Chern and Shen, Section 6.3 |
| `GoodCover` | a finite cover by strongly convex sets; Lean asks for less, see the beginning of Section 3 | do Carmo, Chapter 3, Proposition 4.2 |
| `CupCommutes`, `DoubleCoverSequence`, `CircleBundleSequence`, `ProjectiveBundle`, `HalfTurnCoefficients` | graded commutativity; Gysin sequences of a double covering and of a circle bundle; the projective bundle; the Künneth formula for a trivial action | Hatcher, Theorems 3.11, 3.15, 3.18 and 4D.1, Section 4.D; Milnor and Stasheff, Theorem 12.2 with its version modulo 2 on p. 144, Corollary 12.3 |

## 4. Where Lean differs from the paper

1. **Proposition 2.1 is not formalized in full.** The paper states |I(i,2m) − 2 I(i,m)| ≤ n. Lean uses the weaker bound 3(n − 1), which follows from the bound by the mean index. It is enough for Theorem 1.1, also on the three-sphere, where the paper uses the bound 3 and Lean uses 6. For the local groups Lean proves that they vanish outside the degrees I to I + 2n − 1. The paper has the smaller range I to I + ν, where ν is the nullity. The splitting at a crossing is proved for every finite group of rotations and reflections of the circle, also on the loops fixed by a rotation (`Crossing.borel_splitting` and `Crossing.borel_splitting_fixed` in `RecipLen/LoopCross/Loops.lean`). As in the paper, it stands under the assumption that the sum of the reciprocal lengths converges, which the proof of Theorem 1.1 refutes. The other parts of the proposition that the proof needs are in `RecipLen/Local.lean`, `RecipLen/Geometry/Main.lean` and `RecipLen/LoopCross/`.
2. **Proposition 2.1 and Lemma 3.2 rest on printed theorems.** The paper gives its own arguments for these points in its Appendices A and B. Lean takes the published statements in Section 3.1 of this guide and derives from them, with the other inputs of Section 3, the form that the main proof needs.
3. **Localization in high degrees** is proved for rotations of prime order above the dimension of the polygon manifold plus one. For the group of the reversal and the half turn Lean gives no explicit degree. The paper needs only that it holds in all sufficiently high degrees.
4. **Lemma 3.1** is stated with homology in place of cohomology. The groups are finite-dimensional here, so the dimensions are the same.
5. **Propositions 3.3, 4.4 and 5.3** are steps of the proof of Theorem 1.1 and are proved in Lean from the same inputs: `diverges_several_generators` in `RecipLen/Several.lean`, `proposition_4_4` in `RecipLen/OneGenerator.lean` and `three_sphere` in `RecipLen/ThreeSphere.lean`. They are not among the six statements of Section 1, which `lake comparator` checks.
6. **Corollary 1.2 and Remark 3.4 are not in Lean.** The corollary counts the iterates too, and the paper derives it from Theorem 1.1. The remark is about metrics that are not reversible. In Lean every `FinslerMetric` is reversible by definition.
7. The remarks of the paper on earlier work and on methods, and the conjectures and questions of its Section 7, are not statements in Lean.

## 5. Where the proof is

| Part of the paper | Folder or file in `RecipLen/` |
| --- | --- |
| Section 2 and the beginning of Appendix A: images and lengths, tail count | `CommonImage`, `Cover`, `Counting`, `Growth` |
| Proposition 2.1, ordinary part | `Geometry/`, `Derived/Level` |
| Proposition 2.1 in Borel homology, crossings | `Equivariant/`, `LoopCross/` |
| Lemma 3.1, Lemma 3.2, Section 3 | `Lemma31/`, `Geometry/Gromov`, `Section3/`, `Several` |
| Lemma 4.1, Appendix C | `Reparam`, `Fixed/`, `Cuts/`, `Free/`, `Glue`, `Based`, `FillingBound` |
| Localization, Lemmas 4.2 and 4.3, Proposition 4.4 | `Equivariant/Localization`, `FixedSet/`, `Odd/`, `OddJoin`, `OneGenerator` |
| Section 5 | `Sphere3/`, `ThreeSphere` |
| Section 6 | `Cover/`, `Surfaces/`, `Assembly` |
| The lists of inputs | `Lists`, `Assembly`, `Surfaces`, `ThreeSphere`, `Geometry/Inputs` |

`GeodesicReciprocal/` holds counting and algebra that does not mention manifolds, for example Lemma 2.2 and Lemma 2.3. Its data structures are hypotheses there. The proof in `RecipLen/` uses some of these structures and constructs them from the objects of Section 2 of this guide. It does not use the others. None of them is an input of the main theorem.

## 6. How it was checked

See `README.md` for the command. `scripts/check.sh` builds everything from source, looks for forbidden constructions and prints the axioms of the theorems in Section 1.

`Challenge.lean` holds the six statements alone, with open proofs. `lake comparator --config comparator.json` checks that the proved theorems have exactly these statements, use only the three standard axioms, and are accepted by Lean's kernel and by the independent checker NanoDa.
