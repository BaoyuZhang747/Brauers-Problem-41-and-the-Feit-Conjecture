import Feit.CyclicNormExtensionReturns
import Feit.CoefficientNormalIntertwinersR2

/-! The same original character extension supplies the coefficient return
line for the mixed matrix comparison. This is the canonical retained
extension-torsor displacement, lifted to cyclotomic coefficients; no trace
return or line is assumed and no character values are divided. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7MixedOriginalReturnTraceR49
open Representation CyclicNormExtensionReturns

variable {A : Type} [Group A] [Finite A] {r : ℕ}

/-- Exact complex trace identifies the selected coefficient trace. -/
theorem selected_trace_value
    (U : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (chi : Irr A)
    (htrace : ∀ x, (coordinateScalarExtension cyclotomicClosure.subtype U).character x=chi x)
    (x : A) : U.character x=chi.closureValue x := by
  apply Subtype.ext
  rw [Irr.closureValue_coe]
  have hx := htrace x
  rw [coordinateScalarExtension_character] at hx
  exact hx

-- The original regular character's fixed field fixes its SAME model trace.
theorem selected_fixed_trace
    (U : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (chi : Irr A)
    (htrace : ∀ x, (coordinateScalarExtension cyclotomicClosure.subtype U).character x=chi x)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : FixesFieldInCyclotomicClosure chi.field sigma) (x : A) :
    sigma (U.character x)=U.character x := by
  rw [selected_trace_value U chi htrace]
  exact (Irr.fixes_field_iff_fixes_closureValue chi sigma).mp hfix x

variable (N : Subgroup A) [N.Normal] (theta : Irr N) (X : CharacterExtensions N theta)
  (K : IntermediateField ℚ ℂ) (hK : K≤cyclotomicClosure) (htheta : theta.field≤K)
  (hA : BrauerRealisationInput A)
  (sigma : (IntermediateField.restrict hK).fixingSubgroup)

def returnCoefficient : A →* cyclotomicClosureˣ :=
  (LinearCharacterGalois.closure (returnLine N theta X K hK htheta hA sigma)).comp
    (QuotientGroup.mk' N)

@[simp] theorem returnCoefficient_normal (n : N) :
    returnCoefficient N theta X K hK htheta hA sigma (n : A)=1 := by
  have hn : QuotientGroup.mk' N (n : A)=1 := (QuotientGroup.eq_one_iff _).mpr n.property
  simp only [returnCoefficient,MonoidHom.comp_apply,hn,map_one]

/-- The actual chosen X and its actual coefficient model produce the U trace input. -/
theorem original_return_trace
    (U : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (htrace : ∀ x, (coordinateScalarExtension cyclotomicClosure.subtype U).character x=X.val x)
    (x : A) :
    sigma.val (U.character x)=
      (returnCoefficient N theta X K hK htheta hA sigma x : cyclotomicClosure)*U.character x := by
  rw [selected_trace_value U X.val htrace]
  apply Subtype.ext
  have he := congrArg (fun Z : CharacterExtensions N theta => Z x)
    (returnLine_smul N theta X K hK htheta hA sigma)
  rw [CharacterExtensions.smul_apply] at he
  have hg := CharacterExtensions.galois_apply N theta hA sigma.val
    (ExtensionGaloisCocycleAction.fixes_theta N theta K hK htheta sigma) X x
  have he' : (returnLine N theta X K hK htheta hA sigma (QuotientGroup.mk' N x) : ℂ)*X x=
      (sigma.val (X.val.closureValue x) : ℂ) := he.trans hg
  simpa only [returnCoefficient,MonoidHom.comp_apply,IntermediateField.coe_mul,
    LinearCharacterGalois.closure_coe,Irr.closureValue_coe] using he'.symm

/-- Fixation of the original X field kills this exact coefficient line. -/
theorem returnCoefficient_eq_one
    (hfix : FixesFieldInCyclotomicClosure X.val.field sigma.val) :
    returnCoefficient N theta X K hK htheta hA sigma=1 := by
  have he := returnLine_eq_one_of_fixed N theta X K hK htheta hA sigma hfix
  apply MonoidHom.ext
  intro x
  apply Units.ext
  apply Subtype.ext
  simp only [returnCoefficient,MonoidHom.comp_apply,LinearCharacterGalois.closure_coe,
    MonoidHom.one_apply,Units.val_one]
  rw [he]
  rfl

#check selected_trace_value
#check selected_fixed_trace
#check returnCoefficient
#check returnCoefficient_normal
#check original_return_trace
#check returnCoefficient_eq_one
end Feit.E7MixedOriginalReturnTraceR49
