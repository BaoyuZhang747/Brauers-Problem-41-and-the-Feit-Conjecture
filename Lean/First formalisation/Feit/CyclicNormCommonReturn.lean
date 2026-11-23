import Feit.CyclicNormExtensionReturns
import Feit.CyclotomicLinearCharacter
import Feit.CyclotomicCharacterMatrixReturn
import Feit.MatchedTensorNormal

/-! Convert the actual extension-character return and the matching carrier
line into both literal matrix-return equations over the original coefficient
field. The upper representation is the originally supplied representation. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclicNormCommonReturn

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (θ : Irr N) (X : CharacterExtensions N θ)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure) (hθ : θ.field ≤ K)
    (hA : BrauerRealisationInput A) {r : ℕ}
    (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a : A, (R.character a : ℂ) = X a)

include hR

theorem upper_irreducible :
    Representation.IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype R) := by
  letI : Representation.IsIrreducible X.val.realization.representation :=
    X.val.realization.irreducible
  apply MatchedTensorNormal.isIrreducible_of_character_eq X.val.realization.representation
  funext a
  rw [coordinateScalarExtension_character]
  exact (congrFun X.val.realization_character a).trans (hR a).symm

theorem upper_trace_return
    (σ : (IntermediateField.restrict hK).fixingSubgroup) (a : A) :
    σ.val (R.character a) =
      (LinearCharacterGalois.closure
        (CyclicNormExtensionReturns.returnLine N θ X K hK hθ hA σ)
          (QuotientGroup.mk' N a) : cyclotomicClosure) * R.character a := by
  have hcl : R.character a = X.val.closureValue a := by
    apply Subtype.ext
    exact (hR a).trans (Irr.closureValue_coe X.val a).symm
  have he := congrArg (fun Y : CharacterExtensions N θ => Y a)
    (CyclicNormExtensionReturns.returnLine_smul N θ X K hK hθ hA σ)
  rw [CharacterExtensions.smul_apply, CharacterExtensions.galois_apply] at he
  apply Subtype.ext
  rw [hcl, IntermediateField.coe_mul, LinearCharacterGalois.closure_coe,
    Irr.closureValue_coe]
  exact he.symm

theorem commonReturn (H : Subgroup A) (Y : H →* ℂˣ)
    (σ : (IntermediateField.restrict hK).fixingSubgroup)
    (hY : LinearCharacterGalois.coefficient σ.val Y =
      ((CyclicNormExtensionReturns.returnLine N θ X K hK hθ hA σ).comp
        ((QuotientGroup.mk' N).comp H.subtype)) * Y) :
    Nonempty (CyclotomicCommonReturn N H R (CyclotomicLinearCharacter.representation Y) σ.val) := by
  let ℓ := CyclicNormExtensionReturns.returnLine N θ X K hK hθ hA σ
  letI : Representation.IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype R) :=
    upper_irreducible N θ X R hR
  obtain ⟨T, hT⟩ := exists_cyclotomic_matrix_return R σ.val
    ((LinearCharacterGalois.closure ℓ).comp (QuotientGroup.mk' N))
    (upper_trace_return N θ X K hK hθ hA R hR σ)
  refine ⟨{ returnCharacter := LinearCharacterGalois.closure ℓ
            upperConjugator := T
            lowerConjugator := 1
            upper_return := hT
            lower_return := ?_ }⟩
  intro h
  simp only [Units.val_one, one_mul, mul_one]
  have he := CyclotomicLinearCharacter.coefficient_return Y σ.val
    (ℓ.comp ((QuotientGroup.mk' N).comp H.subtype)) hY h
  have hcl : LinearCharacterGalois.closure
      (ℓ.comp ((QuotientGroup.mk' N).comp H.subtype)) h =
        LinearCharacterGalois.closure ℓ (QuotientGroup.mk' N (h : A)) := by
    apply Units.ext
    apply Subtype.ext
    simp only [LinearCharacterGalois.closure_coe]
    rfl
  rw [hcl] at he
  exact he

end Feit.CyclicNormCommonReturn
