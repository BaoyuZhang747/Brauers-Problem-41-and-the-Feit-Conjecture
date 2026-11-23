import Feit.AssociatedCliffordExtension
import Feit.MatchedCliffordExtensions
import Feit.ScalarExtensionHom

/-! The fixed matched upper matrices as a genuine closure-valued extension. -/
noncomputable section

namespace Feit.MatchedPrescribedRecovery
open Feit.MatchedPullbackData Feit.MatchedTensorNormal Feit.AssociatedProjective

universe u
variable {Ω V : Type u} [Group Ω] [Finite Ω] [Group V] [Finite V]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : ConjugationCompatible e c)

local notation "D" => data P e c hc
local notation "R" => upperScalarRepresentation P e c hc

local instance matchedClosureUpperNonempty : Nonempty (Fin P.upperDimension) :=
  upper_dimension_nonempty P

/-- The actual associated upper projective system before coefficient inclusion. -/
abbrev coefficientExtension := (R).cliffordExtension D

/-- Its included normal representation is exactly the one already used in the
matched ordinary Clifford construction. -/
theorem normalScalarExtension_eq :
    coordinateScalarExtension cyclotomicClosure.subtype ((R).normalRepresentation D) =
      MatchedCliffordExtensions.upperNormal P e c hc := by
  apply MonoidHom.ext
  intro n
  apply LinearMap.toMatrix'.injective
  rw [toMatrix_coordinateScalarExtension]
  change (LinearMap.toMatrix' (Matrix.toLin'
      ((R).representation ((D).embed n) : Matrix (Fin P.upperDimension)
        (Fin P.upperDimension) cyclotomicClosure))).map cyclotomicClosure.subtype = _
  rw [LinearMap.toMatrix'_toLin']
  have hn := associated_upper_normal_matrix P D (data_embed_range P e c hc) n
  rw [ScalarRepresentation.projective_normal] at hn
  exact hn

theorem normal_character :
    (coordinateScalarExtension cyclotomicClosure.subtype ((R).normalRepresentation D)).character =
      (theta.pullbackOfEquiv e).character := by
  rw [normalScalarExtension_eq]
  exact MatchedCliffordExtensions.upperNormal_character P e c hc

end Feit.MatchedPrescribedRecovery
