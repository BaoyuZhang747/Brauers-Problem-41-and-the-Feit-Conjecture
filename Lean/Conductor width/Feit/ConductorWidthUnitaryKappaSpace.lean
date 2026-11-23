import Feit.ConductorWidthSympMagnitude
import Feit.ConductorWidthUnitarySmall
import Feit.ConductorWidthCentralHom
import Feit.ConductorWidthCentralQuadratic

/-! Shared actual quadratic central component. All callers use the same
irreducible central character, projector image and literal GU3/SU3 action. -/

noncomputable section
open scoped Classical IsMulCommutative
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary OrdinaryAbelianCharacterLinesR12
open ConductorWidthCentralHom IsotypicStabilizerTraceR2
variable (q : ℕ) [Fact q.Prime]

def kappaIrr (hq : Admissible q) : Irr (normOne q) :=
  (characterEquiv (normOne q)).symm (centralQuadratic q hq)

theorem kappaIrr_apply (hq : Admissible q) (z : normOne q) :
    kappaIrr q hq z = (centralQuadratic q hq z : ℂ) :=
  characterEquiv_symm_apply _ _ _

theorem kappaIrr_degree (hq : Admissible q) : (kappaIrr q hq).degree = 1 :=
  (kappaIrr q hq).realization.degree_eq_one_of_isMulCommutative

theorem kappaIrr_inverse (hq : Admissible q) (z : normOne q) :
    kappaIrr q hq z⁻¹ = kappaIrr q hq z := by
  rw [kappaIrr_apply, kappaIrr_apply, map_inv]
  exact congrArg Units.val (congrArg (fun f : normOne q →* ℂˣ => f z)
    (centralQuadratic_inverse q hq))

def kappaImageIrr (hq : Admissible q) : Irr (scalarHom q).range :=
  imageIrr (scalarHom q) (scalarHom_injective q) (kappaIrr q hq)

theorem kappaImageIrr_degree (hq : Admissible q) : (kappaImageIrr q hq).degree = 1 := by
  rw [kappaImageIrr, imageIrr_degree, kappaIrr_degree]

theorem kappaImageIrr_apply (hq : Admissible q) (z : normOne q) :
    kappaImageIrr q hq (MonoidHom.ofInjective (scalarHom_injective q) z) =
      (centralQuadratic q hq z : ℂ) := by
  rw [kappaImageIrr, imageIrr_apply, kappaIrr_apply]

theorem kappaImageIrr_inverse (hq : Admissible q) (z : (scalarHom q).range) :
    kappaImageIrr q hq z⁻¹ = kappaImageIrr q hq z := by
  obtain ⟨w, rfl⟩ := (MonoidHom.ofInjective (scalarHom_injective q)).surjective z
  rw [← map_inv, kappaImageIrr, imageIrr_apply, imageIrr_apply, kappaIrr_inverse]

def kappaSpace (hq : Admissible q) : Submodule ℂ (RepresentationSpace q hq) :=
  space (sympWeilRestriction q hq) (scalarHom q).range (kappaImageIrr q hq)

def kappaRepresentationGU (hq : Admissible q) : Representation ℂ (GU3 q) (kappaSpace q hq) :=
  ConductorWidthCentralComponent.component (sympWeilRestriction q hq) (scalarHom q).range
    (scalarHom_range_central q) (kappaImageIrr q hq)

def kappaRepresentation (hq : Admissible q) : Representation ℂ (SU3 q) (kappaSpace q hq) :=
  (kappaRepresentationGU q hq).comp (specialInclusion q)

theorem kappaSpace_scalar (hq : Admissible q) (z : normOne q) (v : kappaSpace q hq) :
    sympWeilRestriction q hq (scalarHom q z) v.val = (centralQuadratic q hq z : ℂ) • v.val := by
  obtain ⟨w, hw⟩ := v.property
  have hs := LinearMap.congr_fun (GradedIsotypicTraceR2.subgroup_projector_scalar
    (sympWeilRestriction q hq) (scalarHom q).range (kappaImageIrr q hq)
    (kappaImageIrr_degree q hq) (MonoidHom.ofInjective (scalarHom_injective q) z)) w
  change sympWeilRestriction q hq (scalarHom q z)
      (projector (sympWeilRestriction q hq) (scalarHom q).range (kappaImageIrr q hq) w) =
    kappaImageIrr q hq (MonoidHom.ofInjective (scalarHom_injective q) z) •
      projector (sympWeilRestriction q hq) (scalarHom q).range (kappaImageIrr q hq) w at hs
  rw [hw, kappaImageIrr_apply] at hs
  exact hs

end Feit.ConductorWidthWeil
