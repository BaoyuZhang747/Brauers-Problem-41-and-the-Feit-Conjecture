import Feit.E7A1D6ConstructedNonlinearSourceR55

/-! The actual unipotent-source restriction remains the precise GM2.3.15
applicability input. Derive the restriction of the SAME scalar-twisted source;
no surjectivity of the restricted adjoint quotient is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6ConstructedNonlinearRestrictionR55
open Representation
open E7A1D6ConstructedNonlinearSourceR55 (original_representation)

variable {L H N : Type*} [Group L] [Group H] [Group N] {d : ℕ}
  (psiQ : Representation ℚ H (Fin d → ℚ)) (pi : L →* H)
  (kappa : L →* ℂˣ) (j : N →* L)

/-- Restrict the same operators, without selecting a new representation. -/
theorem original_restriction_eq :
    (original_representation psiQ pi kappa).comp j =
      WreathTensor.scalarTwist (kappa.comp j)
        ((coordinateScalarExtension (algebraMap ℚ ℂ) psiQ).comp (pi.comp j)) := by
  apply MonoidHom.ext
  intro n
  rfl

/-- The cited unipotent restriction is the only irreducibility antecedent. -/
theorem original_restricted_irreducible
    (hpsi : IsIrreducible
      ((coordinateScalarExtension (algebraMap ℚ ℂ) psiQ).comp (pi.comp j))) :
    IsIrreducible ((original_representation psiQ pi kappa).comp j) := by
  rw [original_restriction_eq]
  exact (scalarTwist_irreducible_iff (kappa.comp j) _).mpr hpsi

end Feit.E7A1D6ConstructedNonlinearRestrictionR55
