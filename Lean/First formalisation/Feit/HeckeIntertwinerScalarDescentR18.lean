import Feit.HeckeScalarExtensionR18
import Feit.IntertwinerImageRecognitionR18
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Actual intertwiner generators determine an evaluator. A comparison on
generators gives its full scalar-extension square; faithful flatness then
descends the given extension-field realization to the original field. -/

noncomputable section
open scoped TensorProduct
open Representation

namespace Feit.HeckeIntertwinerScalarDescentR18
open CoxeterHeckePresentationR2

variable (K : Type*) [Field K] {ι G V : Type*} [Monoid G]
  [AddCommGroup V] [Module K V]
  (M : CoxeterMatrix ι) (q : ι → K) (rho : Representation K G V)
  (B : ι → IntertwiningMap rho rho)
  (hquad : ∀ i, ((B i).toLinearMap - algebraMap K (Module.End K V) (q i)) *
    ((B i).toLinearMap + 1) = 0)
  (hbraid : ∀ i j, word (fun a => (B a).toLinearMap) (CoxeterSystem.braidWord M i j) =
    word (fun a => (B a).toLinearMap) (CoxeterSystem.braidWord M j i))

local notation "HK" => CoxeterHeckePresentationR2.Algebra K M q
local notation "Iρ" => IntertwiningMap rho rho

def rawEvaluation : HK →ₐ[K] Module.End K V :=
  evaluate K M q (fun i => (B i).toLinearMap) hquad hbraid

theorem raw_intertwiner (x : HK) :
    ∃ T : Iρ, T.toLinearMap = rawEvaluation K M q rho B hquad hbraid x := by
  refine generator_induction K M q
    (P := fun y => ∃ T : Iρ,
      T.toLinearMap = rawEvaluation K M q rho B hquad hbraid y) ?_ ?_ ?_ ?_ x
  · intro r
    refine ⟨algebraMap K Iρ r, ?_⟩
    rw [(rawEvaluation K M q rho B hquad hbraid).commutes]
    ext v
    simp only [IntertwiningMap.algebraMap_apply, _root_.Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply]
    rfl
  · intro i
    exact ⟨B i, (evaluate_generator K M q _ hquad hbraid i).symm⟩
  · rintro x y ⟨T, hT⟩ ⟨S, hS⟩
    refine ⟨T + S, ?_⟩
    change T.toLinearMap + S.toLinearMap =
      rawEvaluation K M q rho B hquad hbraid (x + y)
    rw [map_add, hT, hS]
  · rintro x y ⟨T, hT⟩ ⟨S, hS⟩
    refine ⟨T * S, ?_⟩
    change T.toLinearMap * S.toLinearMap =
      rawEvaluation K M q rho B hquad hbraid (x * y)
    rw [map_mul, hT, hS]

def evaluation : HK →ₐ[K] Iρ :=
  IntertwinerImageRecognitionR18.lift rho (rawEvaluation K M q rho B hquad hbraid)
    (by
      rintro _ ⟨x, rfl⟩
      exact raw_intertwiner K M q rho B hquad hbraid x)

theorem evaluation_toLinearMap (x : HK) :
    (evaluation K M q rho B hquad hbraid x).toLinearMap =
      rawEvaluation K M q rho B hquad hbraid x := rfl

@[simp] theorem evaluation_generator (i : ι) :
    evaluation K M q rho B hquad hbraid (generator K M q i) = B i := by
  apply IntertwiningMap.ext
  exact evaluate_generator K M q _ hquad hbraid i

variable (L : Type*) [Field L] [_root_.Algebra K L]
  {A : Type*} [Semiring A] [_root_.Algebra L A]
  (comparison : L ⊗[K] IntertwiningMap rho rho ≃ₐ[L] A)
  (Phi : CoxeterHeckePresentationR2.Algebra L M (fun i => algebraMap K L (q i)) ≃ₐ[L] A)
  (hgen : ∀ i, comparison (1 ⊗ₜ[K] B i) =
    Phi (generator L M (fun i => algebraMap K L (q i)) i))

local notation "HL" =>
  CoxeterHeckePresentationR2.Algebra L M (fun i => algebraMap K L (q i))

include hgen in
theorem one_tmul_square (x : HK) :
    comparison (1 ⊗ₜ[K] evaluation K M q rho B hquad hbraid x) =
      Phi (HeckeScalarExtensionR18.coefficientMap K L M q x) := by
  let inc : Iρ →ₐ[K] L ⊗[K] Iρ := _root_.Algebra.TensorProduct.includeRight
  change comparison (inc (evaluation K M q rho B hquad hbraid x)) =
    Phi (HeckeScalarExtensionR18.coefficientMap K L M q x)
  refine generator_induction K M q
    (P := fun y => comparison (inc (evaluation K M q rho B hquad hbraid y)) =
      Phi (HeckeScalarExtensionR18.coefficientMap K L M q y)) ?_ ?_ ?_ ?_ x
  · intro r
    rw [(evaluation K M q rho B hquad hbraid).commutes, inc.commutes,
      IsScalarTower.algebraMap_apply K L (L ⊗[K] Iρ), comparison.commutes,
      (HeckeScalarExtensionR18.coefficientMap K L M q).commutes,
      IsScalarTower.algebraMap_apply K L HL, Phi.commutes]
  · intro i
    simpa only [evaluation_generator, HeckeScalarExtensionR18.coefficientMap_generator,
      inc, _root_.Algebra.TensorProduct.includeRight_apply] using hgen i
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro x y hx hy
    simp only [map_mul, hx, hy]

include hgen in
theorem scalarExtension_square (z : L ⊗[K] HK) :
    comparison ((evaluation K M q rho B hquad hbraid).toLinearMap.baseChange L z) =
      Phi (HeckeScalarExtensionR18.scalarExtension K L M q z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
      have ha (T : Iρ) : a ⊗ₜ[K] T = a • (1 ⊗ₜ[K] T : L ⊗[K] Iρ) := by
        rw [TensorProduct.smul_tmul']
        simp only [smul_eq_mul, mul_one]
      rw [LinearMap.baseChange_tmul, HeckeScalarExtensionR18.scalarExtension_tmul,
        ha, map_smul, map_smul]
      change a • comparison (1 ⊗ₜ[K] evaluation K M q rho B hquad hbraid x) =
        a • Phi (HeckeScalarExtensionR18.coefficientMap K L M q x)
      exact congrArg (fun t : A => a • t)
        (one_tmul_square K M q rho B hquad hbraid L comparison Phi hgen x)

include hgen in
theorem baseChange_bijective :
    Function.Bijective ((evaluation K M q rho B hquad hbraid).toLinearMap.baseChange L) := by
  constructor
  · intro x y h
    apply (HeckeScalarExtensionR18.scalarExtension K L M q).injective
    apply Phi.injective
    rw [← scalarExtension_square K M q rho B hquad hbraid L comparison Phi hgen x,
      ← scalarExtension_square K M q rho B hquad hbraid L comparison Phi hgen y, h]
  · intro y
    refine ⟨(HeckeScalarExtensionR18.scalarExtension K L M q).symm
      (Phi.symm (comparison y)), ?_⟩
    apply comparison.injective
    rw [scalarExtension_square K M q rho B hquad hbraid L comparison Phi hgen,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

include hgen in
theorem evaluation_bijective :
    Function.Bijective (evaluation K M q rho B hquad hbraid) := by
  -- Preserve the native additive monoids used by the quotient and evaluator.
  letI : AddCommGroup HK := Module.addCommMonoidToAddCommGroup K
  letI : AddCommGroup Iρ := Module.addCommMonoidToAddCommGroup K
  apply (Module.FaithfullyFlat.lTensor_bijective_iff_bijective K L
    (evaluation K M q rho B hquad hbraid).toLinearMap).mp
  simpa only [← LinearMap.baseChange_eq_ltensor] using
    baseChange_bijective K M q rho B hquad hbraid L comparison Phi hgen

def descendedEquiv : HK ≃ₐ[K] Iρ :=
  AlgEquiv.ofBijective (evaluation K M q rho B hquad hbraid)
    (evaluation_bijective K M q rho B hquad hbraid L comparison Phi hgen)

@[simp] theorem descendedEquiv_generator (i : ι) :
    descendedEquiv K M q rho B hquad hbraid L comparison Phi hgen (generator K M q i) =
      B i :=
  evaluation_generator K M q rho B hquad hbraid i

theorem descendedEquiv_toLinearMap (x : HK) :
    (descendedEquiv K M q rho B hquad hbraid L comparison Phi hgen x).toLinearMap =
      rawEvaluation K M q rho B hquad hbraid x := rfl

end Feit.HeckeIntertwinerScalarDescentR18
