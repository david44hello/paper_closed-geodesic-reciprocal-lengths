-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.LoopCross.Inputs
public import RecipLen.Odd.Fixed
public import Mathlib.Topology.Homotopy.Basic

/-!
The crossing of one critical level by inclusion, for every field, from the two homotopies which the
source writes down.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology unitInterval

noncomputable section

namespace RecipLen

/-! ### Deformations and inclusions of pairs -/

/-- Two homotopies of a space, one after the other. -/
theorem exists_concat {B : Type} [TopologicalSpace B] (r G : C(I × B, B)) (r0 : ∀ x, r (0, x) = x)
    (G0 : ∀ x, G (0, x) = r (1, x)) :
    ∃ K : C(I × B, B), (∀ x, K (0, x) = x) ∧ (∀ x, K (1, x) = G (1, x)) ∧
      ∀ s x, (∃ t, K (s, x) = r (t, x)) ∨ ∃ t, K (s, x) = G (t, x) := by
  let r₁ : C(B, B) := ⟨fun x ↦ r (1, x), by fun_prop⟩
  let G₁ : C(B, B) := ⟨fun x ↦ G (1, x), by fun_prop⟩
  let P : ContinuousMap.Homotopy (ContinuousMap.id B) r₁ :=
    { toContinuousMap := r, map_zero_left := r0, map_one_left := fun _ ↦ rfl }
  let Q : ContinuousMap.Homotopy r₁ G₁ :=
    { toContinuousMap := G, map_zero_left := G0, map_one_left := fun _ ↦ rfl }
  refine ⟨(P.trans Q).toContinuousMap, (P.trans Q).map_zero_left, (P.trans Q).map_one_left,
    fun s x ↦ ?_⟩
  have h := ContinuousMap.Homotopy.trans_apply P Q (s, x)
  split_ifs at h with hs
  · exact .inl ⟨_, h⟩
  · exact .inr ⟨_, h⟩

/-- If `B` is deformed into `C`, and the deformation keeps `A` and `C`, then the inclusion
`(C, A) → (B, A)` induces isomorphisms in homology. -/
theorem bijective_of_deformation {k : Type} [Field k] (hom : HomotopyInvariance k) {X : Type}
    [TopologicalSpace X] {A C B : Set X} (hAC : A ⊆ C) (hCB : C ⊆ B) (hAB : A ⊆ B)
    (K : C(I × B, B)) (K0 : ∀ x, K (0, x) = x) (KA : ∀ s (x : B), x.1 ∈ A → (K (s, x)).1 ∈ A)
    (KC : ∀ s (x : B), x.1 ∈ C → (K (s, x)).1 ∈ C) (K1 : ∀ x, (K (1, x)).1 ∈ C) (j : ℕ) :
    Function.Bijective (relHomologyMap k hAC hAB subset_rfl hCB j) := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let A' : Set B := {x | x.1 ∈ A}
  let C' : Set B := {x | x.1 ∈ C}
  have hAC' : A' ⊆ C' := fun _ h ↦ hAC h
  have hvA : Set.MapsTo v A' A := fun _ h ↦ h
  have hvC : Set.MapsTo v C' C := fun _ h ↦ h
  have hvB : Set.MapsTo v Set.univ B := fun x _ ↦ x.2
  have b1 : Function.Bijective (relHomologyMapOf k v hAC' hAC hvA hvC j) :=
    Odd.relHomologyMapOf_bijective v hAC' hAC hvA hvC
      ⟨fun y ↦ ⟨⟨y.1, hCB y.2⟩, y.2⟩, by fun_prop⟩ (fun _ h ↦ h) (fun _ ↦ rfl) (fun _ ↦ rfl) j
  have b2 : Function.Bijective (relHomologyMapOf k v (Set.subset_univ A') hAB hvA hvB j) :=
    Odd.relHomologyMapOf_bijective v (Set.subset_univ A') hAB hvA hvB
      ⟨fun y ↦ ⟨y, trivial⟩, by fun_prop⟩ (fun _ h ↦ h) (fun _ ↦ rfl) (fun _ ↦ rfl) j
  let f : C(B, B) := ⟨fun x ↦ K (1, x), by fun_prop⟩
  have fA : Set.MapsTo f A' A' := fun x h ↦ KA 1 x h
  have fC : Set.MapsTo f C' C' := fun x h ↦ KC 1 x h
  have fB : Set.MapsTo f Set.univ C' := fun x _ ↦ K1 x
  let i := relHomologyMapOf k (ContinuousMap.id B) hAC' (Set.subset_univ A')
    (mapsTo_id_of_subset subset_rfl) (mapsTo_id_of_subset (Set.subset_univ C')) j
  let g := relHomologyMapOf k f (Set.subset_univ A') hAC' fA fB j
  have e1 : ∀ x, i (g x) = x := fun x ↦ by
    have h1 := hom B B (ContinuousMap.id B) f K K0 (fun _ ↦ rfl) (Set.subset_univ A')
      (Set.subset_univ A') KA (fun _ _ _ ↦ trivial) (mapsTo_id_of_subset subset_rfl)
      (mapsTo_id_of_subset subset_rfl) fA (Set.mapsTo_univ _ _) j
    refine (mapOf_mapOf k f (ContinuousMap.id B) _ _ _ _ _ _ _ j x).trans ?_
    refine Eq.trans ?_ (LinearMap.congr_fun (h1.symm.trans (relHomologyMapOf_id k _ _ _ j)) x)
    rfl
  have e2 : ∀ x, g (i x) = x := fun x ↦ by
    have h1 := hom B B (ContinuousMap.id B) f K K0 (fun _ ↦ rfl) hAC' hAC' KA KC
      (mapsTo_id_of_subset subset_rfl) (mapsTo_id_of_subset subset_rfl) fA fC j
    refine (mapOf_mapOf k (ContinuousMap.id B) f _ _ _ _ _ _ _ j x).trans ?_
    refine Eq.trans ?_ (LinearMap.congr_fun (h1.symm.trans (relHomologyMapOf_id k _ _ _ j)) x)
    rfl
  have hi : Function.Bijective i :=
    ⟨fun x y h ↦ by rw [← e2 x, ← e2 y, h], fun y ↦ ⟨g y, e1 y⟩⟩
  have sq : ∀ x, relHomologyMap k hAC hAB subset_rfl hCB j
      (relHomologyMapOf k v hAC' hAC hvA hvC j x) =
        relHomologyMapOf k v (Set.subset_univ A') hAB hvA hvB j (i x) := fun x ↦ by
    rw [relHomologyMap_eq]
    exact (mapOf_mapOf k v (ContinuousMap.id X) _ _ _ _ _ _ _ j x).trans
      (mapOf_mapOf k (ContinuousMap.id B) v _ _ _ _ _ _ _ j x).symm
  have hcomp : Function.Bijective (relHomologyMap k hAC hAB subset_rfl hCB j ∘
      relHomologyMapOf k v hAC' hAC hvA hvC j) := by
    rw [show relHomologyMap k hAC hAB subset_rfl hCB j ∘ relHomologyMapOf k v hAC' hAC hvA hvC j =
      relHomologyMapOf k v (Set.subset_univ A') hAB hvA hvB j ∘ i from funext sq]
    exact b2.comp hi
  exact (Function.Bijective.of_comp_iff _ b1).1 hcomp

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- **The two homotopies at one critical level, as the source writes them down.** For a compact
manifold.

[Bangert, Long, *The existence of two closed geodesics on every Finsler 2-sphere*, arXiv
0709.1243v2, proof of Proposition 3.13, pp. 16-17], for a compact Finsler manifold, reversible or
not, whose closed geodesics lie on isolated critical orbits (their standing assumption (Iso), p. 7),
when `u` is the only critical value in `[a,b]` and the critical set `C` at this level consists of
finitely many critical orbits.

First homotopy, with (3.7), p. 7: "We choose a finite-dimensional approximation `Λ̃ = Λ(k̃,ã)` with
`ã > b` [...]. Using the energy non-increasing deformation retraction from `Λ^{ã−}` onto `Λ̃`". It
does not raise the energy, so it restricts to the closed sublevel `Λ^b`: this is `r`. The closed
geodesics below the level `ã` belong to `Λ̃` (p. 6).

Second homotopy: a vector field `X` is built from `−grad Ẽ`, which vanishes on `Λ̃^b` only on `C`;
"a flow line of `X` starting in `Λ̃^b \ Λ̃^{u−}` either reaches `Λ̃^{u−}` in finite time or converges
to some single point in `C ⊂ Λ̃^b`. This allows us to define a homotopy `H : Λ̃^b × [0,1] → Λ̃^b` such
that `H(Λ̃^{u−} × [0,1]) ⊆ Λ̃^{u−}`, and `H₁ = H(·,1)` satisfies `H₁(Λ̃^b) ⊆ Λ̃^{u−} ∪ C`".

Translation. `κ < υ < μ` are `a < u < b`; our energy is twice the energy of the source. `𝒪` is the
set of the critical orbits at the level `υ`. Because `H` follows the flow of `X`, it starts at the
identity and does not move the points of `C`, where `X` is zero; both are written out here.
The vector field uses Lemma 3.5 of the source. Asselle and Mazzucchelli (arXiv 1707.00257v2, footnote on
p. 8) remark that the proof of this lemma "contains a minor inaccuracy: the curve introduced there is
not differentiable at `s = 1`"; their repair (Proposition 3.1 there) is written for Riemannian metrics.
It works for every Finsler metric: for `ζ` in the transverse slice `D` near `c`, let `Z(s) = r₁(s·ζ)` be
the rotated loop, replaced by its polygon. It has one-sided derivatives at `0`, both close to the
velocity field of `c`, and `E(Z(s)) ≤ E(ζ)` gives `E'(ζ)Z'(0+) ≤ 0 ≤ E'(ζ)Z'(0-)`. So a convex
combination of the two, which is transverse to `D`, lies in the kernel of `E'(ζ)`. If `E'(ζ)` also
vanished on `T_ζ D`, then `ζ` would be a critical point, hence `ζ = c`.
The source concludes with rational homology groups; here only the homotopies are taken from it. That
the inclusion induces an isomorphism, and this for every field, is proved below. -/
def CrossingHomotopy : Prop :=
  (∀ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L → F.IsIsolated γ.1) →
  ∀ κ υ μ : ℝ≥0∞, κ < υ → υ < μ → 0 < κ → μ < ⊤ →
    (∀ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L → F.energy γ.1 ∈ Set.Icc κ μ →
      F.energy γ.1 = υ) →
    ∀ 𝒪 : Finset (Set F.LoopSpace), 𝒪.Nonempty →
      (∀ O ∈ 𝒪, ∃ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L ∧ F.energy γ.1 = υ ∧
        F.circle γ.1 = O) →
      (∀ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L → F.energy γ.1 = υ → ∃ O ∈ 𝒪, γ ∈ O) →
      ∃ (P : Set (F.closedLevel μ)) (r : C(I × F.closedLevel μ, F.closedLevel μ)) (H : C(I × P, P)),
        ((∀ x, r (0, x) = x) ∧ (∀ x, r (1, x) ∈ P) ∧ (∀ s, ∀ x ∈ P, r (s, x) = x) ∧
          ∀ s x, F.energy (r (s, x)).1.1 ≤ F.energy x.1.1) ∧
        (∀ x : F.closedLevel μ, (∃ O ∈ 𝒪, x.1 ∈ O) → x ∈ P) ∧
        (∀ x, H (0, x) = x) ∧ (∀ s x, (∃ O ∈ 𝒪, x.1.1 ∈ O) → H (s, x) = x) ∧
        (∀ s x, F.energy x.1.1.1 < υ → F.energy (H (s, x)).1.1.1 < υ) ∧
        ∀ x, F.energy (H (1, x)).1.1.1 < υ ∨ ∃ O ∈ 𝒪, (H (1, x)).1.1 ∈ O

variable {F}

/-- **The crossing of one critical level by inclusion**, for every field, from the printed
homotopies and the homotopy invariance of homology. -/
theorem crossingInclusion_of_homotopy {k : Type} [Field k] (hom : HomotopyInvariance k)
    (hX : F.CrossingHomotopy)
    (hiso : ∀ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L → F.IsIsolated γ.1) :
    F.CrossingInclusion k := by
  intro κ υ μ hκυ hυμ hκ hμ hcrit 𝒪 hne hO hcov hC j
  obtain ⟨P, r, H, ⟨r0, r1, rfix, rE⟩, hCP, H0, HC, HE, H1⟩ :=
    hX hiso κ υ μ hκυ hυμ hκ hμ hcrit 𝒪 hne hO hcov
  let G : C(I × F.closedLevel μ, F.closedLevel μ) :=
    ⟨fun p ↦ (H (p.1, ⟨r (1, p.2), r1 p.2⟩)).1, by fun_prop⟩
  have hG : ∀ s x, G (s, x) = (H (s, ⟨r (1, x), r1 x⟩)).1 := fun _ _ ↦ rfl
  obtain ⟨K, K0, K1, KK⟩ := exists_concat r G r0 fun x ↦ by rw [hG, H0]
  have hmem : ∀ δ : F.LoopSpace, (δ ∈ ⋃ O ∈ 𝒪, O) ↔ ∃ O ∈ 𝒪, δ ∈ O := fun δ ↦ by
    simp only [Set.mem_iUnion, exists_prop]
  have KA : ∀ s (x : F.closedLevel μ), F.energy x.1.1 < υ → F.energy (K (s, x)).1.1 < υ := by
    intro s x hx
    rcases KK s x with ⟨t, e⟩ | ⟨t, e⟩
    · rw [e]; exact (rE t x).trans_lt hx
    · rw [e, hG]; exact HE t _ ((rE 1 x).trans_lt hx)
  refine bijective_of_deformation hom Set.subset_union_left hC _ K K0 KA (fun s x hx ↦ ?_)
    (fun x ↦ ?_) j
  · rcases hx with hx | hx
    · exact .inl (KA s x hx)
    · have hx' := (hmem _).1 hx
      have hxr : ∀ t, r (t, x) = x := fun t ↦ rfix t x (hCP x hx')
      refine .inr ?_
      rcases KK s x with ⟨t, e⟩ | ⟨t, e⟩
      · rw [e, hxr]; exact hx
      · rw [e, hG, HC t ⟨r (1, x), r1 x⟩ (by change ∃ O ∈ 𝒪, (r (1, x)).1 ∈ O; rw [hxr]; exact hx')]
        change (r (1, x)).1 ∈ _
        rw [hxr]; exact hx
  · rw [K1, hG]
    rcases H1 ⟨r (1, x), r1 x⟩ with h | h
    · exact .inl h
    · exact .inr ((hmem _).2 h)

end FinslerMetric

end RecipLen
