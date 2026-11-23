import Feit.HeckeIntertwinerScalarDescentR18
import Feit.B3LinearOriginalHLBasisDescentR49
import Feit.B3LinearOriginalAverageBaseChangeR49

/-! The original complex HL identification and the literal same averaging
operators determine the coefficient-field Hecke equivalence. Generator
comparison, coefficient quadratic/braid relations and descent are derived;
no rational Hecke identification or full matrix splitting is an input. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.B3ConnectedOriginalHeckeDescentR50
open Representation B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalInducedResponseR48 B3LinearOriginalHLBasisDescentR49
open B3LinearOriginalAverageBaseChangeR49 CoxeterHeckePresentationR2
open RadicalAverageTranslationR14

variable {G I : Type*} [Group G] [Fintype G]
  (B : Subgroup G) (beta : B →* ℂˣ)
  (hbeta : ∀ b, ∃ c : ℚ, (beta b : ℂ)=(c : ℂ))
  (K : IntermediateField ℚ ℂ)

local instance subgroupFintype : Fintype B := Fintype.ofFinite B
local instance fieldAdd : AddCommGroup (fieldSpace B beta hbeta K) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance fieldModule : Module K (fieldSpace B beta hbeta K) :=
  Submodule.module (Representation.coindV B.subtype (fieldLine B beta hbeta K))
local instance originalAdd : AddCommGroup (Space B beta) :=
  Submodule.addCommGroup (Representation.coindV B.subtype (linearCharacterRepresentation beta))
local instance originalModule : Module ℂ (Space B beta) :=
  Submodule.module (Representation.coindV B.subtype (linearCharacterRepresentation beta))

def originalCoefficientMap :
    IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K) →ₐ[K]
      IntertwiningMap (original B beta) (original B beta) :=
  ((comparison B beta hbeta K).toAlgHom.restrictScalars K).comp
    _root_.Algebra.TensorProduct.includeRight

theorem originalCoefficientMap_injective :
    Function.Injective (originalCoefficientMap B beta hbeta K) :=
  (comparison B beta hbeta K).injective.comp
    (_root_.Algebra.TensorProduct.includeRight_injective
      (RingHom.injective (algebraMap K ℂ)))

variable (M : CoxeterMatrix I) (param : I → K)
  (TK : I → IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
  (Phi : CoxeterHeckePresentationR2.Algebra ℂ M (fun i => algebraMap K ℂ (param i)) ≃ₐ[ℂ]
    IntertwiningMap (original B beta) (original B beta))
  (U : I → Subgroup G) (representative : I → G) (scale : I → K)
  (hK : ∀ i (f : fieldSpace B beta hbeta K),
    (TK i f).val=scale i • theta (K := K) (U i) (representative i) f.val)
  (hC : ∀ i (f : Space B beta),
    (Phi (generator ℂ M (fun j => algebraMap K ℂ (param j)) i) f).val=
      algebraMap K ℂ (scale i) • theta (K := ℂ) (U i) (representative i) f.val)

include hK hC in
theorem original_generator_comparison (i : I) :
    originalCoefficientMap B beta hbeta K (TK i)=
      Phi (generator ℂ M (fun j => algebraMap K ℂ (param j)) i) := by
  apply IntertwiningMap.toLinearMap_injective (original B beta) (original B beta)
  change (comparison B beta hbeta K (1 ⊗ₜ[K] TK i)).toLinearMap=_
  rw [comparison_one_tmul_toLinearMap]
  exact original_average_conjugation B beta hbeta K (TK i)
    (Phi (generator ℂ M (fun j => algebraMap K ℂ (param j)) i))
    (U i) (representative i) (scale i) (hK i) (hC i)

include hK hC in
theorem original_quadratic (i : I) :
    ((TK i).toLinearMap-algebraMap K (Module.End K (fieldSpace B beta hbeta K)) (param i))*
      ((TK i).toLinearMap+1)=0 := by
  have h : (TK i-algebraMap K
      (IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))
      (param i))*(TK i+1)=0 := by
    apply originalCoefficientMap_injective B beta hbeta K
    simp only [map_mul,map_sub,map_add,map_one,map_zero,AlgHom.commutes]
    rw [original_generator_comparison B beta hbeta K M param TK Phi U representative scale hK hC]
    rw [IsScalarTower.algebraMap_apply K ℂ
      (IntertwiningMap (original B beta) (original B beta))]
    simpa only [map_mul,map_sub,map_add,map_one,map_zero,AlgEquiv.commutes] using
      congrArg Phi (quadratic ℂ M (fun j => algebraMap K ℂ (param j)) i)
  exact congrArg (fun T : IntertwiningMap (fieldInduction B beta hbeta K)
    (fieldInduction B beta hbeta K) => T.toLinearMap) h

include hK hC in
theorem original_braid (i j : I) :
    word (fun k => (TK k).toLinearMap) (CoxeterSystem.braidWord M i j)=
      word (fun k => (TK k).toLinearMap) (CoxeterSystem.braidWord M j i) := by
  have h : word TK (CoxeterSystem.braidWord M i j)=word TK (CoxeterSystem.braidWord M j i) := by
    apply originalCoefficientMap_injective B beta hbeta K
    simp only [word,map_list_prod,List.map_map,Function.comp_def,
      original_generator_comparison B beta hbeta K M param TK Phi U representative scale hK hC]
    simpa only [word,map_list_prod,List.map_map,Function.comp_def] using
      congrArg Phi (braid ℂ M (fun k => algebraMap K ℂ (param k)) i j)
  have hw (w : List I) : (word TK w).toLinearMap=word (fun k => (TK k).toLinearMap) w := by
    induction w with
    | nil => rfl
    | cons k w ih =>
      change (TK k).toLinearMap*(word TK w).toLinearMap=_
      rw [ih]
      rfl
  have hm := congrArg (fun T : IntertwiningMap (fieldInduction B beta hbeta K)
    (fieldInduction B beta hbeta K) => T.toLinearMap) h
  simpa only [hw] using hm

def originalHeckeEquiv : CoxeterHeckePresentationR2.Algebra K M param ≃ₐ[K]
    IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K) :=
  HeckeIntertwinerScalarDescentR18.descendedEquiv K M param (fieldInduction B beta hbeta K) TK
    (original_quadratic B beta hbeta K M param TK Phi U representative scale hK hC)
    (original_braid B beta hbeta K M param TK Phi U representative scale hK hC)
    ℂ (comparison B beta hbeta K) Phi
    (original_generator_comparison B beta hbeta K M param TK Phi U representative scale hK hC)

@[simp] theorem originalHeckeEquiv_generator (i : I) :
    originalHeckeEquiv B beta hbeta K M param TK Phi U representative scale hK hC
      (generator K M param i)=TK i :=
  HeckeIntertwinerScalarDescentR18.descendedEquiv_generator K M param (fieldInduction B beta hbeta K) TK
    (original_quadratic B beta hbeta K M param TK Phi U representative scale hK hC)
    (original_braid B beta hbeta K M param TK Phi U representative scale hK hC)
    ℂ (comparison B beta hbeta K) Phi
    (original_generator_comparison B beta hbeta K M param TK Phi U representative scale hK hC) i

set_option pp.maxSteps 20000 in
#check originalHeckeEquiv
set_option pp.maxSteps 20000 in
#check originalHeckeEquiv_generator
end Feit.B3ConnectedOriginalHeckeDescentR50
