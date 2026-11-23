import Feit.G2ProjectiveSixModelR26

/-! The same faithful line character on the native projective image. -/

noncomputable section
namespace Feit.G2ProjectiveSixCharacterR26
open G2F8CoefficientActionR26 G2FixedSixModelR26 G2FixedSixCharacterR26
open G2ProjectiveSixModelR26

def rangeEquiv : productEmbedding.range ≃* projectiveEmbedding.range :=
  productEquiv.symm.trans projectiveProductEquiv

theorem rangeEquiv_val (x : productEmbedding.range) :
    (rangeEquiv x : ProjectiveAmbient) = ambientEquiv (x : Ambient) := by
  have h := congrArg (fun y : productEmbedding.range => (y : Ambient))
    (productEquiv.apply_symm_apply x)
  change productEmbedding (productEquiv.symm x) = (x : Ambient) at h
  change ambientEquiv (productEmbedding (productEquiv.symm x)) = ambientEquiv (x : Ambient)
  exact congrArg ambientEquiv h

def projectiveV : projectiveEmbedding.range := rangeEquiv vInRange
def projectiveZ : projectiveEmbedding.range := rangeEquiv zInRange

theorem projectiveV_val : (projectiveV : ProjectiveAmbient) =
    SemidirectProduct.inl (projectivization (MatrixNormCarrier.unipotent (1 : F8))) := by
  exact (rangeEquiv_val vInRange).trans ambientEquiv_v

theorem projectiveZ_val : (projectiveZ : ProjectiveAmbient) =
    SemidirectProduct.inr G2F8CoefficientActionR26.frobenius := by
  exact (rangeEquiv_val zInRange).trans ambientEquiv_z

def projectiveLambda : projectiveEmbedding.range →* ℂˣ :=
  lambda.comp rangeEquiv.symm.toMonoidHom

theorem projectiveLambda_injective : Function.Injective projectiveLambda :=
  lambda_injective.comp rangeEquiv.symm.injective

theorem projectiveLambda_v : (projectiveLambda projectiveV : ℂ) = -1 := by
  change (lambda (rangeEquiv.symm (rangeEquiv vInRange)) : ℂ) = -1
  rw [MulEquiv.symm_apply_apply]
  exact lambda_v

theorem projectiveLambda_z : projectiveLambda projectiveZ = zeta3 := by
  change lambda (rangeEquiv.symm (rangeEquiv zInRange)) = zeta3
  rw [MulEquiv.symm_apply_apply]
  exact lambda_z

theorem projectiveLambda_field :
    characterField (fun x => (projectiveLambda x : ℂ)) = cyclotomicField 3 := by
  exact (characterField_comp_eq_of_surjective
    (fun x => (lambda x : ℂ)) rangeEquiv.symm rangeEquiv.symm.surjective).trans lambda_field

theorem projectiveLambda_field_adjoin :
    characterField (fun x => (projectiveLambda x : ℂ)) =
      IntermediateField.adjoin ℚ {(zeta3 : ℂ)} := by
  exact (characterField_comp_eq_of_surjective
    (fun x => (lambda x : ℂ)) rangeEquiv.symm rangeEquiv.symm.surjective).trans
      lambda_field_adjoin

end Feit.G2ProjectiveSixCharacterR26
