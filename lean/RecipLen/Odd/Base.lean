-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Borel
public import RecipLen.FromBased

/-!
The Borel construction of the trivial group and the space itself: the projection induces an
isomorphism in relative homology, because the space of round circles is contractible.
-/

@[expose] public section

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace RecipLen

variable {Y : Type} [MulAction circleIsometries Y] [TopologicalSpace Y]

namespace Borel

/-- The identification of the Borel construction of the trivial group with the product. -/
def split : C(Borel (⊥ : Subgroup circleIsometries) Y, RoundCircles × Y) :=
  lift ⊥ (ContinuousMap.id _) fun g hg e y ↦ by
    obtain rfl := Subgroup.mem_bot.1 hg
    exact Prod.ext (one_smul _ e) (one_smul _ y)

@[simp] theorem split_mk (e : RoundCircles) (y : Y) : split (mk ⊥ e y) = (e, y) := rfl

@[simp] theorem toBase_mk (e : RoundCircles) (y : Y) : toBase (mk ⊥ e y) = y := rfl

/-- The section given by one round circle. -/
def sectionAt (e₀ : RoundCircles) : C(Y, Borel (⊥ : Subgroup circleIsometries) Y) :=
  ⟨fun y ↦ mk ⊥ e₀ y, (continuous_mk ⊥).comp (continuous_const.prodMk continuous_id)⟩

theorem mapsTo_toBase (A : Set Y) : Set.MapsTo toBase (above ⊥ A) A := by
  rintro _ ⟨e, y, hy, rfl⟩
  exact hy

theorem split_snd_mem {A : Set Y} {z : Borel (⊥ : Subgroup circleIsometries) Y}
    (hz : z ∈ above ⊥ A) : (split z).2 ∈ A := by
  obtain ⟨e, y, hy, rfl⟩ := hz
  exact hy

theorem mapsTo_sectionAt (e₀ : RoundCircles) (A : Set Y) :
    Set.MapsTo (sectionAt e₀) A (above ⊥ A) := fun y hy ↦ ⟨e₀, y, hy, rfl⟩

end Borel

namespace Odd

variable (k : Type) [Field k]

/-- The map `H_j^1(B, A; k) → H_j(B, A; k)` induced by the projection. -/
def toBaseHomology {A B : Set Y} (h : A ⊆ B) (j : ℕ) :
    borelHomology ⊥ k h j →ₗ[k] relHomology k h j :=
  relHomologyMapOf k Borel.toBase _ _ (Borel.mapsTo_toBase A) (Borel.mapsTo_toBase B) j

/-- The projection of the Borel construction of the trivial group induces an isomorphism. -/
theorem toBaseHomology_bijective (hE : ContractibleSpace RoundCircles)
    (hom : HomotopyInvariance k) {A B : Set Y} (h : A ⊆ B) (j : ℕ) :
    Function.Bijective (toBaseHomology k h j) := by
  obtain ⟨e₀, ⟨Ψ⟩⟩ := id_nullhomotopic RoundCircles
  let s := relHomologyMapOf k (Borel.sectionAt (Y := Y) e₀) h (Borel.above_mono ⊥ h)
    (Borel.mapsTo_sectionAt e₀ A) (Borel.mapsTo_sectionAt e₀ B) j
  have h1 : ∀ x, toBaseHomology k h j (s x) = x := fun x ↦ by
    have := mapOf_mapOf k (Borel.sectionAt (Y := Y) e₀) Borel.toBase h (Borel.above_mono ⊥ h) h
      (Borel.mapsTo_sectionAt e₀ A) (Borel.mapsTo_sectionAt e₀ B)
      (Borel.mapsTo_toBase A) (Borel.mapsTo_toBase B) j x
    refine this.trans ?_
    have hid : Borel.toBase.comp (Borel.sectionAt (Y := Y) e₀) = ContinuousMap.id Y :=
      ContinuousMap.ext fun _ ↦ rfl
    exact LinearMap.congr_fun (relHomologyMapOf_of_eq_id k hid h _ _ j) x
  have h2 : ∀ x, s (toBaseHomology k h j x) = x := fun x ↦ by
    have h3 := mapOf_mapOf k Borel.toBase (Borel.sectionAt (Y := Y) e₀) (Borel.above_mono ⊥ h) h
      (Borel.above_mono ⊥ h) (Borel.mapsTo_toBase A) (Borel.mapsTo_toBase B)
      (Borel.mapsTo_sectionAt e₀ A) (Borel.mapsTo_sectionAt e₀ B) j x
    refine h3.trans ?_
    let Φ : C(I × Borel (⊥ : Subgroup circleIsometries) Y, Borel (⊥ : Subgroup circleIsometries) Y) :=
      ⟨fun q ↦ Borel.mk ⊥ (Ψ (q.1, (Borel.split q.2).1)) (Borel.split q.2).2,
        (Borel.continuous_mk ⊥).comp ((Ψ.continuous.comp (continuous_fst.prodMk
          (continuous_fst.comp (Borel.split.continuous.comp continuous_snd)))).prodMk
          (continuous_snd.comp (Borel.split.continuous.comp continuous_snd)))⟩
    have hΦ : ∀ (t : I) (D : Set Y), ∀ z ∈ Borel.above ⊥ D, Φ (t, z) ∈ Borel.above ⊥ D := by
      rintro t D _ ⟨e, y, hy, rfl⟩
      exact ⟨Ψ (t, e), y, hy, rfl⟩
    have := hom _ _ (ContinuousMap.id _)
      ((Borel.sectionAt (Y := Y) e₀).comp Borel.toBase) Φ
      (fun z ↦ by
        obtain ⟨⟨e, y⟩, rfl⟩ := Borel.mk_surjective ⊥ z
        exact congrArg (fun e' ↦ Borel.mk ⊥ e' y) (Ψ.apply_zero e))
      (fun z ↦ by
        obtain ⟨⟨e, y⟩, rfl⟩ := Borel.mk_surjective ⊥ z
        exact congrArg (fun e' ↦ Borel.mk ⊥ e' y) (Ψ.apply_one e))
      (Borel.above_mono ⊥ h) (Borel.above_mono ⊥ h) (fun t ↦ hΦ t A) (fun t ↦ hΦ t B)
      (Set.mapsTo_id _) (Set.mapsTo_id _)
      ((Borel.mapsTo_sectionAt e₀ A).comp (Borel.mapsTo_toBase A))
      ((Borel.mapsTo_sectionAt e₀ B).comp (Borel.mapsTo_toBase B)) j
    rw [← this]
    exact LinearMap.congr_fun (relHomologyMapOf_id k _ _ _ j) x
  exact ⟨fun x y hxy ↦ by rw [← h2 x, ← h2 y, hxy], fun x ↦ ⟨s x, h1 x⟩⟩

/-- The projection is compatible with inclusions of pairs. -/
theorem toBaseHomology_naturality {A B A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B') (hA : A ⊆ A')
    (hB : B ⊆ B') (j : ℕ) (x : borelHomology ⊥ k h j) :
    toBaseHomology k h' j (relHomologyMap k (Borel.above_mono ⊥ h) (Borel.above_mono ⊥ h')
      (Borel.above_mono ⊥ hA) (Borel.above_mono ⊥ hB) j x) =
      relHomologyMap k h h' hA hB j (toBaseHomology k h j x) := by
  simp only [relHomologyMap_eq, toBaseHomology, mapOf_mapOf]
  rfl

end Odd

end RecipLen
