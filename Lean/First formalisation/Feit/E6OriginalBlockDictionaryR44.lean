import Feit.E6SameBlockOperatorsR44
import Feit.E6AmbientTensorGraphR44

/-! The full ambient A5*A1 presentation maps to the SAME selected matrix
component and its literal isotypic range. Surjectivity, graph stability and
the original generator actions on that local range are derived. The ambient
presentation, split-matrix decomposition and geometric generator action remain
precise inputs; the component map and local graph/field operators are not free. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace Feit.E6OriginalBlockDictionaryR44
open Representation StandardMatrixProductCornerR2 MatrixComponentRangeR14
open E6SameBlockOperatorsR44 HeckeBlockCorrectionR14 E6A5ComponentGenerationR44

variable {K G V I : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Fintype I] [DecidableEq I] (n : I → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (rho : Representation K G V)
  (phi : MatrixProduct (K := K) n ≃ₐ[K] IntertwiningMap rho rho) (i : I)

theorem block_conjugation_of_full (D : (Module.End K V)ˣ)
    (hD : Commute D.val (component n rho phi i 1).toLinearMap)
    (x y : MatrixProduct (K := K) n)
    (hxy : D.val * (phi x).toLinearMap * D.inv = (phi y).toLinearMap) :
    (blockUnit n rho phi i D hD).val * localAction n rho phi i (x i) *
      (blockUnit n rho phi i D hD).inv = localAction n rho phi i (y i) := by
  apply blockUnit_conjugation n rho phi i D hD
  let F : Module.End K V →ₐ[K] Module.End K V :=
    ((LinearMap.GeneralLinearGroup.toLinearEquiv D).conjAlgEquiv K).toAlgHom
  let P := (component n rho phi i 1).toLinearMap
  have hP : F P = P := by
    change D.val * P * D.inv = P
    rw [hD.eq, mul_assoc, D.val_inv, mul_one]
  have hx : P * (phi x).toLinearMap * P = (component n rho phi i (x i)).toLinearMap := by
    have h := congrArg IntertwiningMap.toLinearMap (component_compress n rho phi i (phi x))
    simpa only [phi.symm_apply_apply, IntertwiningMap.coe_mul, P] using h
  have hy : P * (phi y).toLinearMap * P = (component n rho phi i (y i)).toLinearMap := by
    have h := congrArg IntertwiningMap.toLinearMap (component_compress n rho phi i (phi y))
    simpa only [phi.symm_apply_apply, IntertwiningMap.coe_mul, P] using h
  change F (component n rho phi i (x i)).toLinearMap = _
  rw [← hx, map_mul, map_mul, hP]
  change P * (D.val * (phi x).toLinearMap * D.inv) * P = _
  rw [hxy]
  exact hy

variable (q p : K)
  (E : CoxeterHeckePresentationR2.TypeA K 6 q ⊗[K]
    CoxeterHeckePresentationR2.TypeA K 2 p →ₐ[K] MatrixProduct (K := K) n)

def componentMap : CoxeterHeckePresentationR2.TypeA K 6 q ⊗[K]
    CoxeterHeckePresentationR2.TypeA K 2 p →ₐ[K] Matrix (n i) (n i) K :=
  (Pi.evalAlgHom K (fun j => Matrix (n j) (n j) K) i).comp E

theorem componentMap_surjective (hE : Function.Surjective E) :
    Function.Surjective (componentMap n i q p E) := by
  intro M
  obtain ⟨x, hx⟩ := hE (Pi.single i M)
  refine ⟨x, ?_⟩
  change E x i = M
  rw [hx, Pi.single_eq_same]

variable (hq : q ≠ 0) (hE : Function.Surjective E)
  (Gamma Phi : (Module.End K V)ˣ)
  (hleft : ∀ j : Fin 5,
    Gamma.val * actionMap rho phi.toAlgHom (left E (TypeA5FullTwistProductR43.simple q j)) * Gamma.inv =
      actionMap rho phi.toAlgHom (left E (TypeA5FullTwistProductR43.simple q j.rev)))
  (hright : Gamma.val * actionMap rho phi.toAlgHom (right E
      (CoxeterHeckePresentationR2.generator K (CoxeterMatrix.A 1) (fun _ => p) 0)) * Gamma.inv =
    actionMap rho phi.toAlgHom (right E
      (CoxeterHeckePresentationR2.generator K (CoxeterMatrix.A 1) (fun _ => p) 0)))
  (hPhi : ∀ u : IntertwiningMap rho rho, Commute Phi.val u.toLinearMap)

include hq hE hleft hright in
theorem gamma_block_stable : Commute Gamma.val (component n rho phi i 1).toLinearMap := by
  apply E6AmbientTensorGraphR44.central_commute q hq rho phi.toAlgHom p E hE Gamma hleft hright
    (Pi.single i 1)
  intro a
  apply phi.injective
  simpa only [map_mul, component] using (component_one_central n rho phi i (phi a)).eq

def graphOperator : (Module.End K (blockSpace n rho phi i))ˣ :=
  blockUnit n rho phi i Gamma (gamma_block_stable n rho phi i q p E hq hE Gamma hleft hright)

def fieldOperator : (Module.End K (blockSpace n rho phi i))ˣ :=
  blockUnit n rho phi i Phi (hPhi (component n rho phi i 1))

theorem graph_generator_action (j : Fin 5) :
    (graphOperator n rho phi i q p E hq hE Gamma hleft hright).val *
      actionMap (blockRepresentation n rho phi i) (blockAction n rho phi i).toAlgHom
        (a5Map q p (componentMap n i q p E) (TypeA5FullTwistProductR43.simple q j)) *
      (graphOperator n rho phi i q p E hq hE Gamma hleft hright).inv =
      actionMap (blockRepresentation n rho phi i) (blockAction n rho phi i).toAlgHom
        (a5Map q p (componentMap n i q p E) (TypeA5FullTwistProductR43.simple q j.rev)) := by
  exact block_conjugation_of_full n rho phi i Gamma _ _ _ (hleft j)

theorem field_generator_action (j : Fin 5) :
    (fieldOperator n rho phi i Phi hPhi).val *
      actionMap (blockRepresentation n rho phi i) (blockAction n rho phi i).toAlgHom
        (a5Map q p (componentMap n i q p E) (TypeA5FullTwistProductR43.simple q j)) *
      (fieldOperator n rho phi i Phi hPhi).inv =
      actionMap (blockRepresentation n rho phi i) (blockAction n rho phi i).toAlgHom
        (a5Map q p (componentMap n i q p E) (TypeA5FullTwistProductR43.simple q j)) := by
  apply blockUnit_conjugation n rho phi i Phi _
  have h := hPhi (component n rho phi i
    (a5Map q p (componentMap n i q p E) (TypeA5FullTwistProductR43.simple q j)))
  rw [h.eq, mul_assoc, Phi.val_inv, mul_one]

end Feit.E6OriginalBlockDictionaryR44
