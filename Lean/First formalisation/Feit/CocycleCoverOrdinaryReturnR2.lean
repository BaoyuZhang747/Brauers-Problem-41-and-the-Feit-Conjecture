import Feit.CocycleCoverReturnsR2
import Feit.LinearCharacterGalois
import Feit.OrdinaryRealization

/-! Literal ordinary character returns of the fixed matrix cover model.
The quotient line is the constructed `returnCharacter`, not a second torsor
choice. Published Brauer realization is explicit for the ordinary Galois action. -/

noncomputable section
namespace Feit.CocycleCoverReturnsR2
open CentralCocycleExtension ProjectiveMatrixDuality MatrixCocycleCoverR2

variable {A Z : Type*} [Group A] [CommGroup Z] [Finite A] [Finite Z]
  (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z) (ι : Z →* cyclotomicClosureˣ)
  {r : ℕ} [Nonempty (Fin r)]
  (P : A → (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ)
  (hP1 : P 1 = 1)
  (hPmul : ∀ a b, P a * P b = scalar
    (ι (α (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) * P (a * b))
  (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (v : A ⧸ N → cyclotomicClosureˣ)
  (U : (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ)
  (hU : ∀ a, U * coefficient σ.toRingEquiv (P a) =
    scalar (v (QuotientGroup.mk' N a)) * P a * U)

include hU in
omit [Finite A] [Finite Z] in
theorem upper_trace_return (x : Extension N α) :
    σ ((upperRepresentation N α ι P hP1 hPmul).character x) =
      (returnCharacter N α ι P hP1 hPmul σ.toRingEquiv v U hU
        (QuotientGroup.mk' (normal N α) x) : cyclotomicClosure) *
        (upperRepresentation N α ι P hP1 hPmul).character x := by
  rw [upperRepresentation_character, returnCharacter_mk]
  apply coefficient_trace_return σ.toRingEquiv U
  simpa only [Units.val_mul, coefficient_coe, scalar_coe, Matrix.smul_mul, one_mul]
    using congrArg Units.val (upper_return N α ι P hP1 hPmul σ.toRingEquiv v U hU x)

include hU in
theorem ordinary_return (X : OrdinaryIrreducibleCharacter (Extension N α))
    (hX : ∀ x, X.character x =
      ((upperRepresentation N α ι P hP1 hPmul).character x : ℂ))
    (hG : BrauerRealisationInput (Extension N α)) :
    Irr.galoisConjugate hG σ (Irr.ofOrdinary X) =
      (Irr.ofOrdinary X).twist
        ((Units.map cyclotomicClosure.subtype.toMonoidHom).comp
          ((returnCharacter N α ι P hP1 hPmul σ.toRingEquiv v U hU).comp
            (QuotientGroup.mk' (normal N α)))) := by
  apply Irr.ext
  intro x
  rw [Irr.galoisConjugate_apply, Irr.twist_apply]
  have hx : (Irr.ofOrdinary X).closureValue x =
      (upperRepresentation N α ι P hP1 hPmul).character x := by
    apply Subtype.ext
    rw [Irr.closureValue_coe, Irr.coe_ofOrdinary]
    exact hX x
  rw [hx, upper_trace_return N α ι P hP1 hPmul σ v U hU]
  simp only [IntermediateField.coe_mul, MonoidHom.comp_apply, Units.coe_map,
    Irr.coe_ofOrdinary, hX]
  rfl

include hU in
theorem ordinaryRealization_return
    [Representation.IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype
      (upperRepresentation N α ι P hP1 hPmul))]
    (hG : BrauerRealisationInput (Extension N α)) :
    Irr.galoisConjugate hG σ (Irr.ofOrdinary (ordinaryRealization
      (coordinateScalarExtension cyclotomicClosure.subtype (upperRepresentation N α ι P hP1 hPmul)))) =
      (Irr.ofOrdinary (ordinaryRealization (coordinateScalarExtension cyclotomicClosure.subtype
        (upperRepresentation N α ι P hP1 hPmul)))).twist
        ((Units.map cyclotomicClosure.subtype.toMonoidHom).comp
          ((returnCharacter N α ι P hP1 hPmul σ.toRingEquiv v U hU).comp
            (QuotientGroup.mk' (normal N α)))) := by
  apply ordinary_return N α ι P hP1 hPmul σ v U hU _ _ hG
  intro x
  rw [ordinaryRealization_character, coordinateScalarExtension_character]
  rfl

end Feit.CocycleCoverReturnsR2
