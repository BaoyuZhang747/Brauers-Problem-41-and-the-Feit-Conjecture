import Feit.ConductorWidthSympExists
import Feit.ConductorWidthParityRep
import Feit.ConductorWidthWeilUnique

/-! Canonical normalized full-symplectic Weil representation. Its uniqueness
uses the determinant ratio of actual plus-spaces, not symplectic perfectness.
The restriction to original SU3 agrees with the prior genuine construction. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary
variable (q : ℕ) [Fact q.Prime]

def sympWeilRepresentation (hq : Admissible q) :
    Representation ℂ (Symp q) (RepresentationSpace q hq) :=
  normalizeParityRepresentation (actualParity q hq) (actualParity_square q hq)
    (sympLinearRepresentation q hq) (sympLinearRepresentation_commute q hq)

theorem sympWeilRepresentation_commute (hq : Admissible q) (g : Symp q) :
    Commute (actualParity q hq) (sympWeilRepresentation q hq g) :=
  normalizeParityRepresentation_commute _ _ _ _ g

theorem sympWeilRepresentation_normalized (hq : Admissible q) (g : Symp q) :
    ParityNormalized (actualParity q hq) (actualParity_square q hq)
      ((sympWeilRepresentation q hq).asGroupHom g) (sympWeilRepresentation_commute q hq g) :=
  normalizeParityRepresentation_normalized _ _ _ _ (actualParity_trace q hq) g

theorem sympWeilRepresentation_covariance (hq : Admissible q) (g : Symp q) (h : Heisenberg q) :
    sympWeilRepresentation q hq g * heisenbergRepresentation q hq h =
      heisenbergRepresentation q hq (sympAction q g h) * sympWeilRepresentation q hq g :=
  normalizeParityRepresentation_covariance _ _ _ _ _ _
    (sympLinearRepresentation_covariance q hq) g h

theorem symp_normalized_unique (hq : Admissible q)
    (R : Representation ℂ (Symp q) (RepresentationSpace q hq))
    (hR : ∀ g h, R g * heisenbergRepresentation q hq h =
      heisenbergRepresentation q hq (sympAction q g h) * R g)
    (hc : ∀ g, Commute (actualParity q hq) (R g))
    (hn : ∀ g, ParityNormalized (actualParity q hq) (actualParity_square q hq)
      (R.asGroupHom g) (hc g)) (g : Symp q) :
    R g = sympWeilRepresentation q hq g := by
  letI : Nonempty (Fin (heisenbergCharacter q hq).realization.dimension) :=
    ⟨⟨0, (heisenbergCharacter q hq).realization.degree_pos⟩⟩
  letI : Representation.IsIrreducible (heisenbergRepresentation q hq) :=
    (heisenbergCharacter q hq).realization.irreducible
  obtain ⟨c, he⟩ := action_implementers_scalar (heisenbergRepresentation q hq) (sympAction q)
    (representation_implements _ _ R hR g)
    (representation_implements _ _ (sympWeilRepresentation q hq)
      (sympWeilRepresentation_covariance q hq) g)
  exact congrArg Units.val (eq_of_scalar_of_parityNormalized _ _ (actualParity_trace q hq)
    (R.asGroupHom g) ((sympWeilRepresentation q hq).asGroupHom g)
    (hc g) (sympWeilRepresentation_commute q hq g) (hn g)
    (sympWeilRepresentation_normalized q hq g) c he)

theorem sympWeilRestriction_special (hq : Admissible q) (s : SU3 q) :
    sympWeilRepresentation q hq (unitarySymp q (specialInclusion q s)) =
      unitaryLinearRepresentation q hq (specialInclusion q s) := by
  apply unitary_linearization_restriction_unique q hq
    ((sympWeilRepresentation q hq).comp (unitarySymp q))
  intro g h
  simpa only [MonoidHom.comp_apply, sympAction_unitary] using
    sympWeilRepresentation_covariance q hq (unitarySymp q g) h

end Feit.ConductorWidthWeil
