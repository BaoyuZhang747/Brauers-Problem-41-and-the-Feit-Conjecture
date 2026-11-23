import Feit.E7A1D6NonlinearFieldDataR55
import Feit.CharacterTransport
import Feit.OrdinaryTwistDeterminant

/-! Construct the SAME nonlinear source from the actual rational D4 model,
surjective quotient and scalar character. The original cusp, extension,
restriction and HC occurrence data must refer to this single representation.
Actual root/source population is separate; no final-character Q-model follows. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6ConstructedNonlinearSourceR55
open Representation

variable {L H : Type*} [Group L] [Group H] {d : ℕ}
  (psiQ : Representation ℚ H (Fin d → ℚ)) (pi : L →* H)
  (kappa : L →* ℂˣ)

/-- Literal scalar twist of the inflated rational coordinate model. -/
def original_representation : Representation ℂ L (Fin d → ℂ) :=
  WreathTensor.scalarTwist kappa
    ((coordinateScalarExtension (algebraMap ℚ ℂ) psiQ).comp pi)

/-- Both retained invariant-subspace equivalences apply to this exact model. -/
theorem original_irreducible (hpi : Function.Surjective pi)
    (hirr : IsIrreducible (coordinateScalarExtension (algebraMap ℚ ℂ) psiQ)) :
    IsIrreducible (original_representation psiQ pi kappa) := by
  apply (scalarTwist_irreducible_iff kappa _).mpr
  exact (isIrreducible_comp_iff_of_surjective _ pi hpi).mpr hirr

/-- The source trace identification is computed, rather than assumed. -/
theorem original_trace (l : L) :
    (original_representation psiQ pi kappa).character l =
      (kappa l : ℂ) *
        (coordinateScalarExtension (algebraMap ℚ ℂ) psiQ).character (pi l) := by
  change LinearMap.trace ℂ (Fin d → ℂ)
    ((kappa l : ℂ) • (coordinateScalarExtension (algebraMap ℚ ℂ) psiQ) (pi l)) = _
  simp [Representation.character]

/-- Populate the exact source-model interface for this same representation. -/
def original_source_model (hkappa : ∀ l, kappa l ^ 2 = 1) :
    E7A1D6NonlinearFieldDataR55.RationalSourceModel H
      (original_representation psiQ pi kappa) where
  psiQ := psiQ
  pi := pi
  kappa := kappa
  hkappa := hkappa
  htrace := original_trace psiQ pi kappa

end Feit.E7A1D6ConstructedNonlinearSourceR55
