-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.Assemble
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.NhdsSet

/-!
Further standard theorems, used for the augmentation of the right cut: the Künneth theorem, the
relative Serre spectral sequence in the form of a vanishing statement, and the Thom class of the
graph of a map close to the identity.
-/

@[expose] public section

open scoped BigOperators Manifold ContDiff Topology

noncomputable section

namespace RecipLen.Cuts

variable (k : Type) [Field k]

/-- The weak homotopy lifting property for cubes [Dold, Partitions of unity in the theory of
fibrations, Section 5]: homotopies which are constant on the first half of the interval can be
lifted. Every Serre fibration has this property. It is enough for the Serre spectral sequence, since
the inclusion of the fibre in the homotopy fibre is still a weak equivalence. -/
def HasWeakLifting {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (π : C(E, B)) : Prop :=
  ∀ (d : ℕ) (f : C(Fin d → Iv, E)) (H : C((Fin d → Iv) × Iv, B)),
    (∀ x (s : Iv), (s : ℝ) ≤ 1 / 2 → H (x, s) = π (f x)) →
    ∃ H' : C((Fin d → Iv) × Iv, E), (∀ x, H' (x, 0) = f x) ∧ ∀ y, π (H' y) = H y

/-- [Dold, Lectures on Algebraic Topology, VI.12, Künneth formulas for spaces; for CW complexes also
Hatcher, Theorem 3B.6 with Corollary 3B.7], the Künneth theorem with coefficients in a field: the
homology of `(X × Y, A × Y)` is spanned by the cross products of classes of `(X, A)` and classes of
`Y`. -/
def Kunneth (cp : CrossProduct k) : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (N : ℕ)
    (z : Chain k (X × Y) N), bdryFrom k _ N z ∈ chainsIn k (A ×ˢ (Set.univ : Set Y)) (N - 1) →
    z ∈ nul k (A ×ˢ (Set.univ : Set Y)) N ⊔ Submodule.span k
      {v | ∃ (p q : ℕ) (h : p + q = N) (x : Chain k X p) (y : Chain k Y q),
        bdryFrom k X p x ∈ chainsIn k A (p - 1) ∧ bdryFrom k Y q y = 0 ∧ v = cp.cross h x y}

/-- [Hatcher, Spectral Sequences (Chapter 5 of Algebraic Topology, online), the Serre spectral sequence
for homology with the part "Relative Versions"; McCleary, A User's Guide to Spectral Sequences,
Theorem 5.1, asks in addition for a connected fibre], the Serre spectral
sequence of `(E, F) → (B, b)`: if all terms `H_i(B, b) ⊗ H_(N-i)(F)` of total degree `N` vanish, then
`H_N(E, F) = 0`. -/
def SerreVanishing : Prop :=
  ∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B] [SimplyConnectedSpace B] (π : C(E, B))
    (_ : HasWeakLifting π) (b : B) (N : ℕ),
    (∀ i ≤ N, (∀ x : Chain k B i, bdryFrom k B i x ∈ chainsIn k {b} (i - 1) → x ∈ nul k {b} i) ∨
      cyc k (Set.univ : Set (π ⁻¹' {b} : Set E)) (N - i) ≤ bds k Set.univ (N - i)) →
    ∀ s : Chain k E N, bdryFrom k E N s ∈ chainsIn k (π ⁻¹' {b}) (N - 1) → s ∈ nul k (π ⁻¹' {b}) N

/-- The part of the slice `{w | (o, w) ∈ V₀}` over `W₀`. -/
abbrev rim {M : Type} (o : M) (V₀ W₀ : Set (M × M)) : Set {w : M | (o, w) ∈ V₀} :=
  {w | (o, (w : M)) ∈ W₀}

/-- The Thom class of the graph of a map close to the identity, near the slice `{o} × M`. The graph
lies in the neighbourhood `U` of the diagonal and does not contain `(o, o)`; `V₀` is a larger tube
around it, `W₀` the complement of a smaller closed tube, and `Υ` a cocycle in the Thom class. This is
the construction of the source. The structure asks only for two open sets and a cocycle with the
properties below; that `V₀` is a tube, its slice a disk and `W₀` the complement of a tube is not a
field. -/
structure ThomData {M : Type} [TopologicalSpace M] (n : ℕ) (o : M) (U : Set (M × M)) where
  V₀ : Set (M × M)
  W₀ : Set (M × M)
  openV : IsOpen V₀
  openW : IsOpen W₀
  cover : V₀ ∪ W₀ = Set.univ
  sub : V₀ ⊆ U
  base : (o, o) ∈ W₀
  base' : (o, o) ∉ V₀
  Υ : Cochain k (M × M) n
  Υ_mem : Υ ∈ relCocycles k W₀ n
  /-- in the source this is the complement of the smaller disk in the slice -/
  simply : SimplyConnectedSpace {w : M | (o, w) ∈ W₀}
  /-- its homology relative to `o` vanishes in degrees `0`, `1` and from `n` on -/
  compl : ∀ i, (i = 0 ∨ i = 1 ∨ n ≤ i) → ∀ x : Chain k {w : M | (o, w) ∈ W₀} i,
    bdryFrom k _ i x ∈ chainsIn k {⟨o, base⟩} (i - 1) → x ∈ nul k {⟨o, base⟩} i
  /-- a generator `a₀` of the homology of the slice relative to its rim, on which the Thom class is
  `1`; in the source the slice is a disk -/
  a₀ : Chain k {w : M | (o, w) ∈ V₀} n
  a₀_rel : bdryFrom k _ n a₀ ∈ chainsIn k (rim o V₀ W₀) (n - 1)
  a₀_eval : evalCochain (pullCochain k
    (⟨fun w ↦ (o, (w : M)), by fun_prop⟩ : C({w : M | (o, w) ∈ V₀}, M × M)) n Υ) a₀ = 1
  slice_top : ∀ x : Chain k {w : M | (o, w) ∈ V₀} n,
    bdryFrom k _ n x ∈ chainsIn k (rim o V₀ W₀) (n - 1) →
      ∃ c : k, x - c • a₀ ∈ nul k (rim o V₀ W₀) n
  slice_other : ∀ i ≠ n, ∀ x : Chain k {w : M | (o, w) ∈ V₀} i,
    bdryFrom k _ i x ∈ chainsIn k (rim o V₀ W₀) (i - 1) →
      x ∈ nul k (rim o V₀ W₀) i

/-- [Milnor-Stasheff, Characteristic Classes, on the Thom class, with Corollary 11.2; Bredon, Topology
and Geometry, VI.11; Hatcher, Theorem 3.26 and Proposition 3.29; the graph, the tube which avoids
`(o, o)` and the Thom cocycle are printed in CDZ, arXiv 2612.19995v1, p. 16]:
for a closed simply connected `n`-manifold with `n ≥ 3` there is a diffeomorphism arbitrarily close to
the identity which moves `o`; its graph has a tube inside any neighbourhood of the diagonal, and a Thom class, which restricts to the generator on the normal
slice at `o`. The slice is a disk, and its complement in `M` is simply connected without homology in
degrees at least `n`. -/
def ThomClass : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M], 3 ≤ n →
    ∀ (o : M) (U : Set (M × M)), U ∈ 𝓝ˢ (Set.diagonal M) → Nonempty (ThomData k n o U)

end RecipLen.Cuts
