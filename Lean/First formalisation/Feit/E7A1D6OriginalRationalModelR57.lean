import Feit.BrauerRealisation

/-! Coordinates for the SAME finite-dimensional rational realization used
for the adjoint D4 cuspidal character. The published Geck existence and
actual character identification remain precise inputs. Only a basis is
chosen; no rational model is inferred from rational character values. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalRationalModelR57

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
  [FiniteDimensional ℚ V]

/-- Matrices of the given rational representation in one chosen finite basis. -/
def coordinates (R : Representation ℚ G V) :
    Representation ℚ G (Fin (Module.finrank ℚ V) → ℚ) :=
  ((Module.finBasis ℚ V).equivFun.conjAlgEquiv ℚ).toMonoidHom.comp R

/-- Scalar extension of these same matrices preserves the prescribed trace. -/
theorem coordinates_character (R : Representation ℚ G V) :
    (coordinateScalarExtension (algebraMap ℚ ℂ) (coordinates R)).character =
      fun g => algebraMap ℚ ℂ (R.character g) := by
  funext g
  rw [coordinateScalarExtension_character]
  exact congrArg (algebraMap ℚ ℂ)
    (LinearMap.trace_conj' (R g) (Module.finBasis ℚ V).equivFun)

/-- Apply the actual rational realization to the SAME character function. -/
theorem original_source_affords (R : Representation ℚ G V) (psi : G → ℂ)
    (hsource : (fun g => algebraMap ℚ ℂ (R.character g)) = psi) :
    (coordinateScalarExtension (algebraMap ℚ ℂ) (coordinates R)).character = psi :=
  (coordinates_character R).trans hsource

end Feit.E7A1D6OriginalRationalModelR57
