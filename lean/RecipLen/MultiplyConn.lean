-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Multiply
public import RecipLen.Sphere3.Theory
public import Mathlib.Algebra.Homology.ConcreteCategory

/-!
Multiplication by a class of the ambient space and the connecting maps of triples; the product of
two multiplications; two multiplications commute up to sign.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators

noncomputable section

namespace RecipLen

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X]

/-! ### The connecting map of a triple on representatives -/

section Conn

variable {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (j : ℕ)

variable (k) in
/-- The projection of chains to the chains of a pair is natural for inclusions. -/
theorem relProj_naturality {A' B' : Set X} (h : A ⊆ B) (h' : A' ⊆ B') (hA : A ⊆ A') (hB : B ⊆ B')
    (q : ℕ) (c : (setComplex k B).X q) :
    ((SSetPair.chainComplexMap (subsetPairMap h h' hA hB) (ModuleCat.of k k)).f q).hom
      (relProj k h q c) = relProj k h' q (relIncl k hB q c) :=
  (congrArg (fun f ↦ (ModuleCat.Hom.hom f) c) (HomologicalComplex.congr_hom
    (((SSetPair.chainComplexFunctorπ (ModuleCat.{0} k)).app (ModuleCat.of k k)).naturality
      (subsetPairMap h h' hA hB)) q)).symm

theorem bdry_mem_pairCycles {z : Chain k X (j + 1)}
    (hz : z ∈ cyclesMod (chainsIn k B) (chainsIn k C) (j + 1)) :
    bdry k X j z ∈ cyclesMod (chainsIn k A) (chainsIn k B) j := by
  cases j with
  | zero => exact mem_cyclesMod_zero.2 (mem_cyclesMod_succ.1 hz).2
  | succ i =>
    refine mem_cyclesMod_succ.2 ⟨(mem_cyclesMod_succ.1 hz).2, ?_⟩
    rw [bdry_bdry]
    exact zero_mem _

/-- The connecting map takes the class of a relative cycle to the class of its boundary. -/
theorem tripleConn_class (c : preCycles k (A := B) (B := C) (j + 1))
    (b : preCycles k (A := A) (B := B) j)
    (hb : realize k B j b.1 = bdry k X j (realize k C (j + 1) c.1)) :
    tripleConn k hAB hBC j (simplicialClass k hBC (j + 1) c) = simplicialClass k hAB j b := by
  have hS := tripleShort_exact k hAB hBC
  let S := tripleShort k hAB hBC
  let x₂ : S.X₂.X (j + 1) := relProj k (hAB.trans hBC) (j + 1) c.1
  refine hS.δ_apply' (j + 1) j (by simp) (simplicialClass k hBC (j + 1) c)
    ((S.X₂.pOpcycles (j + 1)).hom x₂) (simplicialCycle k hAB j b) ?_ ?_
  · -- both sides are the class of the projection of `c`
    have e1 : (HomologicalComplex.opcyclesMap S.g (j + 1)).hom ((S.X₂.pOpcycles (j + 1)).hom x₂) =
        (S.X₃.pOpcycles (j + 1)).hom ((S.g.f (j + 1)).hom x₂) :=
      congrArg (fun f ↦ (ModuleCat.Hom.hom f) x₂) (HomologicalComplex.p_opcyclesMap S.g (j + 1))
    have e2 : (S.g.f (j + 1)).hom x₂ = relProj k hBC (j + 1) c.1 := by
      refine (relProj_naturality k (hAB.trans hBC) hBC hAB subset_rfl (j + 1) c.1).trans ?_
      refine congrArg (relProj k hBC (j + 1)) (realize_injective k C (j + 1) ?_)
      exact realize_relIncl k subset_rfl (j + 1) c.1
    have e3 : (S.X₃.homologyι (j + 1)).hom (simplicialClass k hBC (j + 1) c) =
        (S.X₃.pOpcycles (j + 1)).hom ((S.X₃.iCycles (j + 1)).hom (simplicialCycle k hBC (j + 1) c)) :=
      congrArg (fun f : S.X₃.cycles (j + 1) ⟶ S.X₃.opcycles (j + 1) ↦
        (ModuleCat.Hom.hom f) (simplicialCycle k hBC (j + 1) c))
        (show S.X₃.homologyπ (j + 1) ≫ S.X₃.homologyι (j + 1) =
          S.X₃.iCycles (j + 1) ≫ S.X₃.pOpcycles (j + 1) by simp)
    refine (e1.trans ?_).trans e3.symm
    rw [e2]
    exact congrArg _ (iCycles_simplicialCycle k hBC (j + 1) c).symm
  · apply (ModuleCat.mono_iff_injective (S.X₂.iCycles j)).1 inferInstance
    have e1 : (S.X₂.iCycles j).hom ((HomologicalComplex.cyclesMap S.f j).hom
        (simplicialCycle k hAB j b)) =
        (S.f.f j).hom ((S.X₁.iCycles j).hom (simplicialCycle k hAB j b)) :=
      congrArg (fun f ↦ (ModuleCat.Hom.hom f) (simplicialCycle k hAB j b))
        (HomologicalComplex.cyclesMap_i S.f j)
    have e2 : (S.X₂.iCycles j).hom ((S.X₂.opcyclesToCycles (j + 1) j).hom
        ((S.X₂.pOpcycles (j + 1)).hom x₂)) = (S.X₂.d (j + 1) j).hom x₂ := by
      have h1 : S.X₂.pOpcycles (j + 1) ≫ S.X₂.opcyclesToCycles (j + 1) j ≫ S.X₂.iCycles j =
          S.X₂.d (j + 1) j := by
        rw [HomologicalComplex.pOpcycles_opcyclesToCycles_assoc, HomologicalComplex.toCycles_i]
      exact congrArg (fun f ↦ (ModuleCat.Hom.hom f) x₂) h1
    refine (e1.trans ?_).trans e2.symm
    have e3 : (S.X₁.iCycles j).hom (simplicialCycle k hAB j b) = relProj k hAB j b.1 :=
      iCycles_simplicialCycle k hAB j b
    rw [e3]
    refine (relProj_naturality k hAB (hAB.trans hBC) subset_rfl hBC j b.1).trans ?_
    refine Eq.trans ?_ (relProj_d k (hAB.trans hBC) j c.1)
    refine congrArg (relProj k (hAB.trans hBC) j) (realize_injective k C j ?_)
    rw [realize_relIncl, realize_d]
    exact hb

/-- **The connecting map on explicit classes**: `∂[z] = [∂z]`. -/
theorem relHomologyEquiv_tripleConn (z : cyclesMod (chainsIn k B) (chainsIn k C) (j + 1)) :
    relHomologyEquiv k hAB j
        (tripleConn k hAB hBC j ((relHomologyEquiv k hBC (j + 1)).symm (HomologyMod.mk z))) =
      HomologyMod.mk ⟨bdry k X j z.1, bdry_mem_pairCycles j z.2⟩ := by
  obtain ⟨c, hc⟩ := exists_realize k z.2.1
  have hc' : c ∈ preCycles k (A := B) (B := C) (j + 1) := by
    rw [preCycles, Submodule.mem_comap, hc]; exact z.2
  obtain ⟨b, hb⟩ := exists_realize k (mem_cyclesMod_succ.1 z.2).2
  have hb' : b ∈ preCycles k (A := A) (B := B) j := by
    rw [preCycles, Submodule.mem_comap, hb]; exact bdry_mem_pairCycles j z.2
  have e1 : (relHomologyEquiv k hBC (j + 1)).symm (HomologyMod.mk z) =
      simplicialClass k hBC (j + 1) ⟨c, hc'⟩ := by
    rw [LinearEquiv.symm_apply_eq, relHomologyEquiv_class]
    exact congrArg HomologyMod.mk (Subtype.ext hc.symm)
  rw [e1, tripleConn_class hAB hBC j ⟨c, hc'⟩ ⟨b, hb'⟩ (by rw [hb, hc]), relHomologyEquiv_class]
  exact congrArg HomologyMod.mk (Subtype.ext hb)

/-- **The cap product with a class of degree one anticommutes with the connecting map.** -/
theorem tripleConn_capHom_one (x : CochainCohomology k (∅ : Set X) 1)
    (y : relHomology k hBC (j + 1 + 1)) :
    tripleConn k hAB hBC j (capHom x hBC (j + 1) y) =
      -capHom x hAB j (tripleConn k hAB hBC (j + 1) y) := by
  obtain ⟨c, rfl⟩ := CochainCohomology.mk_surjective x
  obtain ⟨u, rfl⟩ := (relHomologyEquiv k hBC (j + 1 + 1)).symm.surjective y
  obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective u
  apply (relHomologyEquiv k hAB j).injective
  have e1 : capHom (CochainCohomology.mk c) hBC (j + 1)
      ((relHomologyEquiv k hBC (j + 1 + 1)).symm (HomologyMod.mk z)) =
      (relHomologyEquiv k hBC (j + 1)).symm (HomologyMod.mk
        ⟨cap (add_comm 1 (j + 1)) c.1 z.1, cap_mem_pairCycles _ c.2.2 z.2⟩) := by
    simp only [capHom, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rfl
  rw [e1, relHomologyEquiv_tripleConn, map_neg]
  have e2 : relHomologyEquiv k hAB j (capHom (CochainCohomology.mk c) hAB j
      (tripleConn k hAB hBC (j + 1)
        ((relHomologyEquiv k hBC (j + 1 + 1)).symm (HomologyMod.mk z)))) =
      HomologyMod.mk ⟨cap (add_comm 1 j) c.1 (bdry k X (j + 1) z.1),
        cap_mem_pairCycles _ c.2.2 (bdry_mem_pairCycles (j + 1) z.2)⟩ := by
    simp only [capHom, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact congrArg (capClass (add_comm 1 j) (CochainCohomology.mk c))
      (relHomologyEquiv_tripleConn hAB hBC (j + 1) z)
  rw [e2, ← map_neg]
  refine congrArg HomologyMod.mk (Subtype.ext ?_)
  change bdry k X j (cap (add_comm 1 (j + 1)) c.1 z.1) =
    -cap (add_comm 1 j) c.1 (bdry k X (j + 1) z.1)
  rw [bdry_cap_of_cocycle (add_comm 1 j) c.1 c.2.2]
  simp

end Conn

/-! ### Two multiplications -/

section Product

variable {A B : Set X}

/-- `c ⌢ (c' ⌢ z) = (c' ⌣ c) ⌢ z`. -/
theorem cap_cap {p q n r s : ℕ} (h' : p + r = n) (h : q + s = r) (c' : Cochain k X p)
    (c : Cochain k X q) (z : Chain k X n) :
    cap h c (cap h' c' z) = cap (show p + q + s = n by omega) (cup c' c) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | single σ a =>
    rw [cap_single, map_smul, cap_single, cap_single, smul_smul]
    simp only [cup, comp_simplexMap_comp]
    have e : (backMap h' ∘ backMap h : Fin (s + 1) → Fin (n + 1)) =
        backMap (show p + q + s = n by omega) := by
      funext i
      exact Fin.ext (by simp only [backMap, Function.comp_apply]; omega)
    rw [e]
    congr 1

end Product

end RecipLen
