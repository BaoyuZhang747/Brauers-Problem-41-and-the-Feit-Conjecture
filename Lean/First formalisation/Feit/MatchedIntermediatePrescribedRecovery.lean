import Feit.PrescribedCharacterRecovery
import Feit.MatchedClosureExtension
import Feit.MatchedIntermediateCharacters

/-!
# Prescribed-character recovery at every intermediate subgroup

The fixed closure-valued Clifford extension is restricted literally to J.
Brauer's explicit realization input for J and the ordinary Above condition
then produce a parameter for the existing intermediate matched tensor.
-/

noncomputable section
set_option maxHeartbeats 1200000

namespace Feit.MatchedIntermediatePrescribedRecovery
open Feit.MatchedPullbackData Feit.ProjectiveCochains Feit.CliffordHom

universe u
variable {Ω V : Type u} [Group Ω] [Finite Ω] [Group V] [Finite V]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : ConjugationCompatible e c) (J : Subgroup V) (hNJ : N' ≤ J)

local notation "D" => data P e c hc
local notation "R" => upperScalarRepresentation P e c hc

local instance matchedIntermediatePrescribedUpperNonempty : Nonempty (Fin P.upperDimension) :=
  MatchedTensorNormal.upper_dimension_nonempty P

/-- The original normal character with the ambient subgroup type changed. -/
def normalCharacter : OrdinaryIrreducibleCharacter (N'.subgroupOf J) :=
  (theta.pullbackOfEquiv e).pullback (normalInclusionAt N' J)
    (normalInclusionAt_surjective N' J hNJ)

/-- The original actual closure extension, restricted without any new choice. -/
abbrev coefficientExtension :=
  (MatchedPrescribedRecovery.coefficientExtension P e c hc).restrictTo J

theorem normal_character :
    (coordinateScalarExtension cyclotomicClosure.subtype
      (((R).normalRepresentation D).comp (normalInclusionAt N' J))).character =
      (normalCharacter (theta := theta) e J hNJ).character := by
  funext n
  change (coordinateScalarExtension cyclotomicClosure.subtype
      ((R).normalRepresentation D)).character (normalInclusionAt N' J n) =
    (theta.pullbackOfEquiv e).character (normalInclusionAt N' J n)
  exact congrFun (MatchedPrescribedRecovery.normal_character P e c hc)
    (normalInclusionAt N' J n)

variable (h : BrauerRealisationInput J) (χ : OrdinaryIrreducibleCharacter J)

abbrev dimension : ℕ :=
  CliffordHom.Extension.prescribedDimension
    (ρ := ((R).normalRepresentation D).comp (normalInclusionAt N' J)) h χ

def matrices : J ⧸ N'.subgroupOf J →
    (Matrix (Fin (dimension P e c hc J h χ))
      (Fin (dimension P e c hc J h χ)) cyclotomicClosure)ˣ :=
  (coefficientExtension P e c hc J).prescribedMatrices h χ

theorem matrices_hasMatrixFactor :
    HasMatrixFactor (fun q r => (MatchedIntermediateCharacters.factor P e c hc J q r)⁻¹)
      (fun q => (matrices P e c hc J h χ q :
        Matrix (Fin (dimension P e c hc J h χ))
          (Fin (dimension P e c hc J h χ)) cyclotomicClosure)) :=
  (coefficientExtension P e c hc J).prescribedMatrices_hasMatrixFactor h χ

/-- Every prescribed ordinary character above the restricted normal character
is the upper tensor for actual recovered closure matrices. -/
theorem recovery
    (hAbove : Irr.LiesAbove (N'.subgroupOf J).subtype
      (Irr.ofOrdinary (normalCharacter (theta := theta) e J hNJ)) (Irr.ofOrdinary χ)) :
    MatchedIntermediateCharacters.ParameterIrreducible J (matrices P e c hc J h χ) ∧
    Nonempty (Representation.Equiv
      (MatchedIntermediateCharacters.upperRepresentation P e c hc J
        (matrices P e c hc J h χ) (matrices_hasMatrixFactor P e c hc J h χ)) χ.representation) ∧
    (MatchedIntermediateCharacters.upperRepresentation P e c hc J
      (matrices P e c hc J h χ) (matrices_hasMatrixFactor P e c hc J h χ)).character = χ.character := by
  letI : Representation.IsIrreducible
      (coordinateScalarExtension cyclotomicClosure.subtype ((R).normalRepresentation D)) := by
    rw [MatchedPrescribedRecovery.normalScalarExtension_eq]
    infer_instance
  letI : Representation.IsIrreducible
      (coordinateScalarExtension cyclotomicClosure.subtype
        (((R).normalRepresentation D).comp (normalInclusionAt N' J))) := by
    change Representation.IsIrreducible
      ((coordinateScalarExtension cyclotomicClosure.subtype ((R).normalRepresentation D)).comp
        (normalInclusionAt N' J))
    exact (isIrreducible_comp_iff_of_surjective _ _
      (normalInclusionAt_surjective N' J hNJ)).mpr inferInstance
  exact (coefficientExtension P e c hc J).prescribedRecovery_of_liesAbove h
    (normalCharacter (theta := theta) e J hNJ) χ (normal_character P e c hc J hNJ) hAbove
    (AssociatedIntermediate.upper D R J) (AssociatedIntermediate.upper_factor D R J)
    (fun g => by
      change ((R).projective D (g : V) : Matrix (Fin P.upperDimension) (Fin P.upperDimension) cyclotomicClosure) =
        LinearMap.toMatrix' (Matrix.toLin' ((R).projective D (g : V) : Matrix (Fin P.upperDimension) (Fin P.upperDimension) cyclotomicClosure))
      exact (LinearMap.toMatrix'_toLin' _).symm)

include h in
theorem exists_parameter_for_character
    (hAbove : Irr.LiesAbove (N'.subgroupOf J).subtype
      (Irr.ofOrdinary (normalCharacter (theta := theta) e J hNJ)) (Irr.ofOrdinary χ)) :
    ∃ (b : ℕ) (B : J ⧸ N'.subgroupOf J → (Matrix (Fin b) (Fin b) cyclotomicClosure)ˣ)
      (hB : HasMatrixFactor
        (fun q r => (MatchedIntermediateCharacters.factor P e c hc J q r)⁻¹)
        (fun q => (B q : Matrix (Fin b) (Fin b) cyclotomicClosure))),
      MatchedIntermediateCharacters.ParameterIrreducible J B ∧
      (MatchedIntermediateCharacters.upperRepresentation P e c hc J B hB).character = χ.character := by
  have hr := recovery P e c hc J hNJ h χ hAbove
  exact ⟨dimension P e c hc J h χ, matrices P e c hc J h χ,
    matrices_hasMatrixFactor P e c hc J h χ, hr.1, hr.2.2⟩

end Feit.MatchedIntermediatePrescribedRecovery
