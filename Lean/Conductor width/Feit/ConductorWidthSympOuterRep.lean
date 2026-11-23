import Feit.ConductorWidthParitySign
import Feit.ConductorWidthSympMagnitude

/-! The literal symplectic outer lift acts by a genuine invertible operator.
Its square and graph covariance are derived from the actual group identities.
Restriction to the quadratic central component remains a separate operation. -/

noncomputable section
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary
variable (q : ℕ) [Fact q.Prime]

def outerWeilOperator (hq : Admissible q) :
    (Module.End ℂ (RepresentationSpace q hq))ˣ :=
  (sympWeilRepresentation q hq).asGroupHom (outerSymp q)

theorem outerWeilOperator_square (hq : Admissible q) :
    (outerWeilOperator q hq : Module.End ℂ (RepresentationSpace q hq)) *
      (outerWeilOperator q hq : Module.End ℂ (RepresentationSpace q hq)) = -actualParity q hq := by
  change sympWeilRepresentation q hq (outerSymp q) * sympWeilRepresentation q hq (outerSymp q) = _
  rw [← map_mul, ← pow_two, outerSymp_square, sympWeilRepresentation_negation]

theorem outerWeilOperator_covariance (hq : Admissible q) (h : Heisenberg q) :
    (outerWeilOperator q hq : Module.End ℂ (RepresentationSpace q hq)) *
      heisenbergRepresentation q hq h =
      heisenbergRepresentation q hq (outerAutomorphism q h) * outerWeilOperator q hq := by
  simpa only [outerWeilOperator, Representation.asGroupHom_apply, sympAction_outer] using
    sympWeilRepresentation_covariance q hq (outerSymp q) h

theorem outerWeilOperator_graph (hq : Admissible q) (g : GU3 q) :
    (outerWeilOperator q hq : Module.End ℂ (RepresentationSpace q hq)) *
      sympWeilRestriction q hq g =
      sympWeilRestriction q hq (graphGeneral q g) * outerWeilOperator q hq := by
  have he := congrArg (sympWeilRepresentation q hq) (outerSymp_conjugation q g)
  rw [map_mul, map_mul] at he
  have hi : sympWeilRepresentation q hq (outerSymp q)⁻¹ *
      sympWeilRepresentation q hq (outerSymp q) = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hh := congrArg (fun T : Module.End ℂ (RepresentationSpace q hq) =>
    T * sympWeilRepresentation q hq (outerSymp q)) he
  change sympWeilRepresentation q hq (outerSymp q) *
      sympWeilRepresentation q hq (unitarySymp q g) =
    sympWeilRepresentation q hq (unitarySymp q (graphGeneral q g)) *
      sympWeilRepresentation q hq (outerSymp q)
  simpa only [mul_assoc, hi, mul_one] using hh

theorem outerWeilOperator_special_graph (hq : Admissible q) (g : SU3 q) :
    (outerWeilOperator q hq : Module.End ℂ (RepresentationSpace q hq)) *
      sympWeilRestriction q hq (specialInclusion q g) =
      sympWeilRestriction q hq (specialInclusion q (graphInvolution q g)) * outerWeilOperator q hq := by
  simpa only [graphGeneral_specialInclusion] using
    outerWeilOperator_graph q hq (specialInclusion q g)

end Feit.ConductorWidthWeil
