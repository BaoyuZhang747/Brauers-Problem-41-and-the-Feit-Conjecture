import Feit.B3ConnectedOriginalFieldR50
import Feit.B3ConnectedOriginalPrincipalR50
import Feit.B3LinearOriginalHLBasisDescentR49
import Feit.MatrixComponentScalarExtensionR19

/-! The SAME original rational-line induced model supplies the complex
commutant by natural base change. Its full split coefficient algebra therefore
constructs the complex algebra and all action comparisons, rather than taking
those comparisons or a selected trace as new inputs. Literal Carter averages
supply field commutation, covariance and period for every original principal
constituent. The precise full HL splitting and occurrence are still explicit. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.B3ConnectedOriginalPrincipalModelR50
open Representation StandardMatrixProductCornerR2
open B3LinearOriginalInducedResponseR48 B3LinearOriginalFieldModelComparisonR48
open B3LinearOriginalFieldOperatorsR49 B3LinearOriginalHLBasisDescentR49
open CoinducedAutomorphismTransportR13 (subgroupEquiv)
open RadicalAverageTranslationR14 (theta)

variable {G W I : Type*} [Group G] [Fintype G]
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

variable [Fintype I] [DecidableEq I] (n : I → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (alpha : MatrixProduct (K := K) n ≃ₐ[K]
    IntertwiningMap (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K))

def originalComplexAlgebra : MatrixProduct (K := ℂ) n ≃ₐ[ℂ]
    IntertwiningMap (original B beta) (original B beta) :=
  MatrixComponentScalarExtensionR19.matrixDecomposition K ℂ n alpha
    (comparison B beta hbeta K)

theorem original_complex_action (a : MatrixProduct (K := K) n) :
    (originalComparison B beta hbeta K).toLinearEquiv.conj
      ((alpha a).toLinearMap.baseChange ℂ) =
    (originalComplexAlgebra B beta hbeta K n alpha
      (PrimitiveMatrixScalarExtensionR2.coefficientMap n K.subtype a)).toLinearMap := by
  have hm : MatrixComponentScalarExtensionR19.matrixProductEquiv K ℂ n
      (1 ⊗ₜ[K] a)=PrimitiveMatrixScalarExtensionR2.coefficientMap n K.subtype a := by
    funext i
    exact one_smul ℂ ((a i).map (algebraMap K ℂ))
  have hs : (MatrixComponentScalarExtensionR19.matrixProductEquiv K ℂ n).symm
      (PrimitiveMatrixScalarExtensionR2.coefficientMap n K.subtype a)=1 ⊗ₜ[K] a := by
    apply (MatrixComponentScalarExtensionR19.matrixProductEquiv K ℂ n).injective
    exact (AlgEquiv.apply_symm_apply _ _).trans hm.symm
  change _ = (comparison B beta hbeta K
    ((Algebra.TensorProduct.congr (_root_.AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ) alpha)
      ((MatrixComponentScalarExtensionR19.matrixProductEquiv K ℂ n).symm _))).toLinearMap
  rw [hs]
  exact (comparison_one_tmul_toLinearMap B beta hbeta K (alpha a)).symm

variable (phi : MulAut G) (hB : B.map phi.toMonoidHom=B)
  (hline : ∀ b : B, beta (subgroupEquiv phi B B hB b)=beta b)
  (basis : Module.Basis W K (IntertwiningMap
    (fieldInduction B beta hbeta K) (fieldInduction B beta hbeta K)))
  (U : W → Subgroup G) (representative : W → G) (scale : W → K)
  (hU : ∀ w, (U w).map phi.toMonoidHom=U w)
  (hfixed : ∀ w, phi (representative w)=representative w)
  (hoperator : ∀ w (f : fieldSpace B beta hbeta K),
    ((basis w) f).val=scale w • theta (K := K) (U w) (representative w) f.val)

include alpha hB hline hU hfixed hoperator in
theorem original_principal_upper (hK : K=⊥) (j0 : ∀ i, n i)
    (chi : OrdinaryIrreducibleCharacter G)
    (f : IntertwiningMap chi.representation (original B beta)) (hf : f≠0) :
    ∃ X : OrdinaryIrreducibleCharacter (CyclicAutomorphismAmbient.Ambient phi),
      X.field=⊥ ∧ ∀ g, X.character (SemidirectProduct.inl g)=chi.character g := by
  exact B3ConnectedOriginalPrincipalR50.original_principal_rational_upper K n
    (fieldInduction B beta hbeta K) (original B beta) alpha
    (originalComplexAlgebra B beta hbeta K n alpha)
    (originalComparison B beta hbeta K)
    (original_complex_action B beta hbeta K n alpha) hK j0 phi
    (fieldUnit B beta hbeta K phi hB hline)
    (B3ConnectedOriginalFieldR50.original_full_commutant B beta hbeta K phi hB hline
      basis U representative scale hU hfixed hoperator)
    (field_conjugation B beta hbeta K phi hB hline)
    (field_period B beta hbeta K phi hB hline) chi f hf

set_option pp.maxSteps 20000 in
#check originalComplexAlgebra
set_option pp.maxSteps 20000 in
#check original_complex_action
set_option pp.maxSteps 20000 in
#check original_principal_upper
end Feit.B3ConnectedOriginalPrincipalModelR50
