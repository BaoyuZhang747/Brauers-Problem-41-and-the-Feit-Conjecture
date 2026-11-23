import Feit.ConductorWidthUnitaryKappaOuter
import Feit.ConductorWidthQuadraticProjectorGaloisC

/-! Exact trace bridge from the prescribed involution on the actual κ-space
to the quadratic projector average used in the Galois-field calculation. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary IsotypicStabilizerTraceR2 ConductorWidthProjectorOperator
variable (q : ℕ) [Fact q.Prime]
local instance : Fintype (normOne q) := Fintype.ofFinite _
local instance : Fintype (scalarHom q).range := Fintype.ofFinite _

theorem kappaOperator_trace (hq : Admissible q) (s : SU3 q) :
    LinearMap.trace ℂ (kappaSpace q hq) (kappaOperator q hq * kappaRepresentation q hq s) =
      quadraticProjectorTrace q hq (outerSymp q * unitarySymp q (specialInclusion q s)) := by
  let R := sympWeilRestriction q hq
  let A : Module.End ℂ (RepresentationSpace q hq) :=
    (outerWeilOperator q hq : Module.End ℂ (RepresentationSpace q hq)) * R (specialInclusion q s)
  have ha (z : (scalarHom q).range) : A * R z.val = R z⁻¹.val * A := by
    have hc : R (specialInclusion q s) * R z.val = R z.val * R (specialInclusion q s) := by
      rw [← map_mul, ← map_mul]
      congr 1
      exact Subgroup.mem_center_iff.mp (scalarHom_range_central q z.property) _
    dsimp only [A]
    rw [mul_assoc, hc, ← mul_assoc, outerWeilOperator_inverts_scalars, mul_assoc]
  have hr : restricted R (scalarHom q).range (kappaImageIrr q hq) A ha
      (kappaImageIrr_inverse q hq) = kappaOperator q hq * kappaRepresentation q hq s := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rfl
  rw [← hr]
  change LinearMap.trace ℂ (space R (scalarHom q).range (kappaImageIrr q hq))
      (restricted R (scalarHom q).range (kappaImageIrr q hq) A ha
        (kappaImageIrr_inverse q hq)) = _
  rw [restricted_trace_formula, Irr.apply_one, kappaImageIrr_degree, Nat.cast_one, one_div]
  unfold quadraticProjectorTrace linearWeightedAverage
  let e := MonoidHom.ofInjective (scalarHom_injective q)
  have hc : Nat.card (scalarHom q).range = Nat.card (normOne q) :=
    (Nat.card_congr e.toEquiv).symm
  rw [hc]
  congr 1
  rw [← Equiv.sum_comp e.toEquiv (fun z => kappaImageIrr q hq z⁻¹ *
    LinearMap.trace ℂ (RepresentationSpace q hq) (A * R z.val))]
  apply Finset.sum_congr rfl
  intro z _
  have he : kappaImageIrr q hq (e.toEquiv z)⁻¹ = (centralQuadratic q hq z⁻¹ : ℂ) := by
    change kappaImageIrr q hq (e z)⁻¹ = _
    rw [← map_inv]
    exact kappaImageIrr_apply q hq z⁻¹
  rw [he]
  congr 1
  change LinearMap.trace ℂ (RepresentationSpace q hq)
      (sympWeilRepresentation q hq (outerSymp q) *
        sympWeilRepresentation q hq (unitarySymp q (specialInclusion q s)) *
        sympWeilRepresentation q hq (unitarySymp q (scalarHom q z))) =
    (sympWeilRepresentation q hq).character
      (unitarySymp q (scalarHom q z) * (outerSymp q * unitarySymp q (specialInclusion q s)))
  rw [← map_mul, ← map_mul]
  exact (sympWeilRepresentation q hq).char_mul_comm _ _

end Feit.ConductorWidthWeil
