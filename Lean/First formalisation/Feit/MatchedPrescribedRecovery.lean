import Feit.PrescribedCharacterRecovery
import Feit.MatchedClosureExtension
import Feit.MatchedTensorCharacters

/-!
# Prescribed upper-character recovery for the actual matched matrices

Every prescribed ordinary character lying above the transported normal
character has a constructed closure-valued inverse-factor matrix parameter,
conditional only on the explicit published Brauer realization input. The
upper tensor is the existing matched tensor constructor with exactly that
parameter, and affords the originally prescribed character.
-/

noncomputable section
set_option maxHeartbeats 1200000

namespace Feit.MatchedPrescribedRecovery
open Feit.MatchedPullbackData Feit.MatchedTensorNormal Feit.MatchedTensorSystems
open Feit.ProjectiveCochains Feit.AssociatedProjective

universe u
variable {Ω V : Type u} [Group Ω] [Finite Ω] [Group V] [Finite V]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : ConjugationCompatible e c)

local notation "D" => data P e c hc
local notation "R" => upperScalarRepresentation P e c hc

local instance matchedPrescribedUpperNonempty : Nonempty (Fin P.upperDimension) :=
  upper_dimension_nonempty P

variable (h : BrauerRealisationInput V) (χ : OrdinaryIrreducibleCharacter V)

/-- The actual finite normal Hom dimension determined by this character. -/
abbrev dimension : ℕ :=
  CliffordHom.Extension.prescribedDimension (ρ := (R).normalRepresentation D) h χ

/-- The actual closure matrices recovered for this prescribed character. -/
def matrices : V ⧸ N' → (Matrix (Fin (dimension P e c hc h χ))
    (Fin (dimension P e c hc h χ)) cyclotomicClosure)ˣ :=
  (coefficientExtension P e c hc).prescribedMatrices h χ

omit [Finite V] in
theorem matrices_hasMatrixFactor :
    HasMatrixFactor (fun q r => (factor P e c hc q r)⁻¹)
      (fun q => (matrices P e c hc h χ q : Matrix (Fin (dimension P e c hc h χ))
        (Fin (dimension P e c hc h χ)) cyclotomicClosure)) :=
  (coefficientExtension P e c hc).prescribedMatrices_hasMatrixFactor h χ

/-- Recovery applies to every prescribed upper ordinary character lying above
the transported normal character. No upper tensor character is selected first. -/
theorem recovery
    (hAbove : Irr.LiesAbove N'.subtype (Irr.ofOrdinary (theta.pullbackOfEquiv e))
      (Irr.ofOrdinary χ)) :
    MatchedTensorCharacters.ParameterIrreducible (matrices P e c hc h χ) ∧
    Nonempty (Representation.Equiv
      (upperRepresentation P e c hc (matrices P e c hc h χ)
        (matrices_hasMatrixFactor P e c hc h χ)) χ.representation) ∧
    (upperRepresentation P e c hc (matrices P e c hc h χ)
      (matrices_hasMatrixFactor P e c hc h χ)).character = χ.character := by
  letI : Representation.IsIrreducible
      (coordinateScalarExtension cyclotomicClosure.subtype ((R).normalRepresentation D)) := by
    rw [normalScalarExtension_eq]
    infer_instance
  exact (coefficientExtension P e c hc).prescribedRecovery_of_liesAbove h
    (theta.pullbackOfEquiv e) χ (normal_character P e c hc) hAbove
    ((R).projective D) ((R).hasMatrixFactor D) (fun g => by
      change ((R).projective D g : Matrix (Fin P.upperDimension) (Fin P.upperDimension) cyclotomicClosure) =
        LinearMap.toMatrix' (Matrix.toLin' ((R).projective D g : Matrix (Fin P.upperDimension) (Fin P.upperDimension) cyclotomicClosure))
      exact (LinearMap.toMatrix'_toLin' _).symm)

include h in
/-- An implementation-independent existence interface for final matched-map
assembly, retaining the exact inverse factor and prescribed trace. -/
theorem exists_parameter_for_character
    (hAbove : Irr.LiesAbove N'.subtype (Irr.ofOrdinary (theta.pullbackOfEquiv e))
      (Irr.ofOrdinary χ)) :
    ∃ (b : ℕ) (B : V ⧸ N' → (Matrix (Fin b) (Fin b) cyclotomicClosure)ˣ)
      (hB : HasMatrixFactor (fun q r => (factor P e c hc q r)⁻¹)
        (fun q => (B q : Matrix (Fin b) (Fin b) cyclotomicClosure))),
      MatchedTensorCharacters.ParameterIrreducible B ∧
      (upperRepresentation P e c hc B hB).character = χ.character := by
  have hr := recovery P e c hc h χ hAbove
  exact ⟨dimension P e c hc h χ, matrices P e c hc h χ,
    matrices_hasMatrixFactor P e c hc h χ, hr.1, hr.2.2⟩

end Feit.MatchedPrescribedRecovery
