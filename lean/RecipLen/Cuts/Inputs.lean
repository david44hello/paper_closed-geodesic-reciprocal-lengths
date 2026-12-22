-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.Basic
public import RecipLen.Cuts.Algebra

/-!
Standard theorems of algebraic topology which are not in the library, in the form in which the two
cuts use them. They enter as named hypotheses.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace RecipLen.Cuts

variable (k : Type) [Field k]

/-- The chains all of whose simplices lie in one of the sets of the family `𝒰`. -/
def smallChains {X : Type} [TopologicalSpace X] (𝒰 : Set (Set X)) (q : ℕ) :
    Submodule k (Chain k X q) :=
  Finsupp.supported k k {σ | ∃ U ∈ 𝒰, ∀ t, σ t ∈ U}

/-- [Hatcher, Proposition 2.21], small simplices: for an open cover `𝒰` the inclusion of the
`𝒰`-small chains in all chains is an isomorphism in homology. Equivalently the quotient complex
has no homology: a chain with `𝒰`-small boundary is `𝒰`-small up to a boundary. (In degree `0`
every chain is `𝒰`-small.) -/
def SmallSimplices : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
    ∀ (q : ℕ) (z : Chain k X (q + 1)), bdry k X q z ∈ smallChains k 𝒰 q →
      ∃ w, z - bdry k X (q + 1) w ∈ smallChains k 𝒰 (q + 1)

/-- The homology cross product on singular chains: the Eilenberg-Zilber shuffle map
[Hatcher, Section 3.B; Dold, Lectures on Algebraic Topology, VI.12], with its boundary formula, its
value on points, and its behaviour under the cap product and the slant product [Dold, Chapter VII;
Spanier, Section 6.1]. The last four fields are the usual formulas for relative homology classes,
written with representing chains; on chains they follow from the naturality by acyclic models. -/
structure CrossProduct where
  cross : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q n : ℕ}, p + q = n →
    Chain k X p →ₗ[k] Chain k Y q →ₗ[k] Chain k (X × Y) n
  /-- naturality -/
  natural : ∀ {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
    [TopologicalSpace Y'] (f : C(X, X')) (g : C(Y, Y')) {p q n : ℕ} (h : p + q = n)
    (x : Chain k X p) (y : Chain k Y q),
      push k (f.prodMap g) n (cross h x y) = cross h (push k f p x) (push k g q y)
  /-- the boundary formula, second factor of degree zero -/
  bdry_zero_right : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p n : ℕ}
    (h : p + 0 = n) (x : Chain k X (p + 1)) (y : Chain k Y 0),
      bdry k (X × Y) n (cross (by omega) x y) = cross h (bdry k X p x) y
  /-- the boundary formula, first factor of degree zero -/
  bdry_zero_left : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q n : ℕ}
    (h : 0 + q = n) (x : Chain k X 0) (y : Chain k Y (q + 1)),
      bdry k (X × Y) n (cross (by omega) x y) = cross h x (bdry k Y q y)
  /-- the boundary formula in positive degrees -/
  bdry_succ : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q n : ℕ}
    (h : p + (q + 1) = n) (h' : (p + 1) + q = n) (x : Chain k X (p + 1)) (y : Chain k Y (q + 1)),
      bdry k (X × Y) n (cross (by omega) x y) =
        cross h (bdry k X p x) y + (-1 : k) ^ (p + 1) • cross h' x (bdry k Y q y)
  /-- the product with a point on the right -/
  pt_right : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : ℕ} (x : Chain k X p)
    (b : Y), cross (Nat.add_zero p) x (pt k b) =
      push k ((ContinuousMap.id X).prodMk (ContinuousMap.const X b)) p x
  /-- the product with a point on the left -/
  pt_left : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : ℕ} (a : X)
    (y : Chain k Y q), cross (Nat.zero_add q) (pt k a) y =
      push k ((ContinuousMap.const Y a).prodMk (ContinuousMap.id Y)) q y
  /-- `(c × 1) ⌢ (u × y) = (c ⌢ u) × y` in `H(X × Y, T × Y)`, for `c` in `H(X, S)`, `u` in
  `H(X; S + T)` and `y` in `H(Y)` -/
  cap_left : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S T : Set X}
    {m q n j N Q : ℕ} (h : m + q = n) (hN : n + j = N) (hQ : q + j = Q) (hmQ : m + Q = N)
    (c : Cochain k X m) (_ : c ∈ relCocycles k S m) (u : Chain k X n)
    (_ : bdryFrom k X n u ∈ chainsIn k S (n - 1) ⊔ chainsIn k T (n - 1))
    (y : Chain k Y j) (_ : bdryFrom k Y j y = 0),
      cap hmQ (pullCochain k (ContinuousMap.fst : C(X × Y, X)) m c) (cross hN u y) -
        cross hQ (cap h c u) y ∈ boundariesMod (chainsIn k (T ×ˢ (Set.univ : Set Y)))
          (chainsIn k Set.univ) Q
  /-- `(1 × c) ⌢ (x × u) = (-1)^(|c||x|) x × (c ⌢ u)` in `H(X × Y, X × T)` -/
  cap_right : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S T : Set Y}
    {m q n j N Q : ℕ} (h : m + q = n) (hN : j + n = N) (hQ : j + q = Q) (hmQ : m + Q = N)
    (c : Cochain k Y m) (_ : c ∈ relCocycles k S m) (u : Chain k Y n)
    (_ : bdryFrom k Y n u ∈ chainsIn k S (n - 1) ⊔ chainsIn k T (n - 1))
    (x : Chain k X j) (_ : bdryFrom k X j x = 0),
      cap hmQ (pullCochain k (ContinuousMap.snd : C(X × Y, Y)) m c) (cross hN x u) -
        (-1 : k) ^ (m * j) • cross hQ x (cap h c u) ∈
          boundariesMod (chainsIn k ((Set.univ : Set X) ×ˢ T)) (chainsIn k Set.univ) Q
  /-- `p_*(a ⌢ (z × y)) = ± (a / y) ⌢ z` for the projection `p` to the first factor, where the slant
  product `a / y` has degree `|a| - |y|`; for `|a| < |y|` this is zero -/
  slant_left : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X}
    {m n j N Q : ℕ} (hN : n + j = N) (hmQ : m + Q = N) (_ : m < j)
    (a : Cochain k (X × Y) m) (_ : a ∈ relCocycles k (S ×ˢ (Set.univ : Set Y)) m)
    (z : Chain k X n) (_ : bdryFrom k X n z ∈ chainsIn k S (n - 1))
    (y : Chain k Y j) (_ : bdryFrom k Y j y = 0),
      push k (ContinuousMap.fst : C(X × Y, X)) Q (cap hmQ a (cross hN z y)) ∈ bds k Set.univ Q
  /-- the same for the projection to the second factor -/
  slant_right : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : Set Y}
    {m n j N Q : ℕ} (hN : j + n = N) (hmQ : m + Q = N) (_ : m < j)
    (a : Cochain k (X × Y) m) (_ : a ∈ relCocycles k ((Set.univ : Set X) ×ˢ S) m)
    (z : Chain k Y n) (_ : bdryFrom k Y n z ∈ chainsIn k S (n - 1))
    (x : Chain k X j) (_ : bdryFrom k X j x = 0),
      push k (ContinuousMap.snd : C(X × Y, Y)) Q (cap hmQ a (cross hN x z)) ∈ bds k Set.univ Q

end RecipLen.Cuts
