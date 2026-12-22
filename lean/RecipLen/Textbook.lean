-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Local
public import RecipLen.Glue

/-!
Standard theorems of algebraic topology which are not in the library, in their textbook form. They
enter as named hypotheses.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal unitInterval

noncomputable section

namespace RecipLen

/-- [Hatcher, Proposition 2.19]: homotopic maps of pairs induce the same map in relative
homology. -/
def HomotopyInvariance (k : Type) [Field k] : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X, Y)) (Φ : C(I × X, Y))
    (_ : ∀ x, Φ (0, x) = f x) (_ : ∀ x, Φ (1, x) = g x)
    {A B : Set X} {A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B')
    (_ : ∀ s, ∀ x ∈ A, Φ (s, x) ∈ A') (_ : ∀ s, ∀ x ∈ B, Φ (s, x) ∈ B')
    (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B')
    (hgA : Set.MapsTo g A A') (hgB : Set.MapsTo g B B') (j : ℕ),
    relHomologyMapOf k f h h' hfA hfB j = relHomologyMapOf k g h h' hgA hgB j

/-- [Hatcher, Theorem 2.20]: excision for two open sets. -/
def Excision (k : Type) [Field k] : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (A B : Set X), IsOpen A → IsOpen B → ∀ j : ℕ,
    Function.Bijective (relHomologyMap k (Set.inter_subset_right : A ∩ B ⊆ B)
      (Set.subset_union_left : A ⊆ A ∪ B) Set.inter_subset_left Set.subset_union_right j)

end RecipLen
