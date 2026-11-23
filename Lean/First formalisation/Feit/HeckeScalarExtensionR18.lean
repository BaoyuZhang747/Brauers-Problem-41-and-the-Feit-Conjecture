import Feit.CoxeterHeckePresentationR2
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.RingTheory.TensorProduct.Basic

/-! Scalar extension of the literal quadratic-and-braid Hecke presentation.
Both maps are constructed by universal evaluation. Their inverse laws are
proved on generators, so no basis or injectivity premise is required. -/
noncomputable section
open scoped TensorProduct
namespace Feit.HeckeScalarExtensionR18
open CoxeterHeckePresentationR2

variable (R K : Type*) [CommRing R] [CommRing K] [_root_.Algebra R K]
  {ι : Type*} (M : CoxeterMatrix ι) (q : ι → R)

local notation "HR" => CoxeterHeckePresentationR2.Algebra R M q
local notation "HK" =>
  CoxeterHeckePresentationR2.Algebra K M (fun i => algebraMap R K (q i))

def coefficientMap : HR →ₐ[R] HK :=
  evaluate R M q (generator K M (fun i => algebraMap R K (q i)))
    (by
      intro i
      simpa only [IsScalarTower.algebraMap_apply R K HK] using
        quadratic K M (fun i => algebraMap R K (q i)) i)
    (braid K M (fun i => algebraMap R K (q i)))

@[simp] theorem coefficientMap_generator (i : ι) :
    coefficientMap R K M q (generator R M q i) =
      generator K M (fun i => algebraMap R K (q i)) i := by
  exact evaluate_generator R M q _ _ _ i

theorem tensor_quadratic (i : ι) :
    ((1 ⊗ₜ[R] generator R M q i : K ⊗[R] HR) -
        algebraMap K (K ⊗[R] HR) (algebraMap R K (q i))) *
      ((1 ⊗ₜ[R] generator R M q i : K ⊗[R] HR) + 1) = 0 := by
  have h := congrArg
    (_root_.Algebra.TensorProduct.includeRight : HR →ₐ[R] K ⊗[R] HR)
    (quadratic R M q i)
  simpa only [map_mul, map_sub, map_add, map_one, map_zero, AlgHom.commutes,
    IsScalarTower.algebraMap_apply R K (K ⊗[R] HR),
    _root_.Algebra.TensorProduct.includeRight_apply] using h

theorem tensor_braid (i j : ι) :
    word (fun a => (1 ⊗ₜ[R] generator R M q a : K ⊗[R] HR))
        (CoxeterSystem.braidWord M i j) =
      word (fun a => (1 ⊗ₜ[R] generator R M q a : K ⊗[R] HR))
        (CoxeterSystem.braidWord M j i) := by
  have h := congrArg
    (_root_.Algebra.TensorProduct.includeRight : HR →ₐ[R] K ⊗[R] HR)
    (braid R M q i j)
  simpa only [word, map_list_prod, List.map_map, Function.comp_def,
    _root_.Algebra.TensorProduct.includeRight_apply] using h

def toTensor : HK →ₐ[K] K ⊗[R] HR :=
  evaluate K M (fun i => algebraMap R K (q i))
    (fun i => 1 ⊗ₜ[R] generator R M q i)
    (tensor_quadratic R K M q) (tensor_braid R K M q)

@[simp] theorem toTensor_generator (i : ι) :
    toTensor R K M q (generator K M (fun i => algebraMap R K (q i)) i) =
      1 ⊗ₜ[R] generator R M q i := by
  exact evaluate_generator K M _ _ _ _ i

def toPresentation : K ⊗[R] HR →ₐ[K] HK :=
  AlgHom.liftEquiv R K HR HK (coefficientMap R K M q)

@[simp] theorem toPresentation_tmul (a : K) (x : HR) :
    toPresentation R K M q (a ⊗ₜ[R] x) = a • coefficientMap R K M q x := rfl

theorem toPresentation_comp_toTensor :
    (toPresentation R K M q).comp (toTensor R K M q) = AlgHom.id K HK := by
  apply hom_ext K M (fun i => algebraMap R K (q i))
  intro i
  simp only [AlgHom.comp_apply, AlgHom.id_apply, toTensor_generator,
    toPresentation_tmul, coefficientMap_generator, one_smul]

theorem toTensor_comp_toPresentation :
    (toTensor R K M q).comp (toPresentation R K M q) =
      AlgHom.id K (K ⊗[R] HR) := by
  apply _root_.Algebra.TensorProduct.ext_ring
  apply hom_ext R M q
  intro i
  change toTensor R K M q
    (toPresentation R K M q (1 ⊗ₜ[R] generator R M q i)) =
      1 ⊗ₜ[R] generator R M q i
  rw [toPresentation_tmul, coefficientMap_generator, one_smul, toTensor_generator]

def scalarExtension : K ⊗[R] HR ≃ₐ[K] HK :=
  AlgEquiv.ofAlgHom (toPresentation R K M q) (toTensor R K M q)
    (toPresentation_comp_toTensor R K M q) (toTensor_comp_toPresentation R K M q)

@[simp] theorem scalarExtension_tmul (a : K) (x : HR) :
    scalarExtension R K M q (a ⊗ₜ[R] x) = a • coefficientMap R K M q x := rfl

@[simp] theorem scalarExtension_generator (i : ι) :
    scalarExtension R K M q (1 ⊗ₜ[R] generator R M q i) =
      generator K M (fun i => algebraMap R K (q i)) i := by
  rw [scalarExtension_tmul, coefficientMap_generator, one_smul]

@[simp] theorem scalarExtension_symm_generator (i : ι) :
    (scalarExtension R K M q).symm
        (generator K M (fun i => algebraMap R K (q i)) i) =
      1 ⊗ₜ[R] generator R M q i := by
  exact toTensor_generator R K M q i

end Feit.HeckeScalarExtensionR18
