import Feit.FiniteGroupHCAveragingR6
import Feit.MarkedUnitaryInternalParabolicR6

/-! Ordinary HC restriction for the actual hyperbolic GU parabolic and its
paired rational Levi. The isotropic-line operator is l=1. No standard-form
identification, Jordan-series comparison, or hook coefficient is asserted. -/

noncomputable section
namespace Feit.MarkedUnitaryHCOperatorsR6
open MarkedUnitaryHyperbolicFormR6 MarkedUnitaryLeviFactorsR6
open MarkedUnitaryInternalParabolicR6 MarkedUnitaryParabolicProjectionR6

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (l v : ℕ)

local instance finiteAmbient : Finite (hyperbolicGU F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance finiteLevi : Finite (unitaryLevi F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def diagonalSection : unitaryLevi F K hquad l v →* parabolic F K hquad l v :=
  (parabolicEquiv F K hquad l v).symm.toMonoidHom.comp (leviInclusion F K hquad l v)

theorem projection_section (x : unitaryLevi F K hquad l v) :
    projection F K hquad l v (diagonalSection F K hquad l v x) = x := by
  change leviProjection F K hquad l v
    (parabolicEquiv F K hquad l v
      ((parabolicEquiv F K hquad l v).symm (leviInclusion F K hquad l v x))) = x
  rw [MulEquiv.apply_symm_apply, leviProjection_inclusion]

def restriction (f : hyperbolicGU F K hquad l v → ℂ) : unitaryLevi F K hquad l v → ℂ :=
  FiniteGroupHCAveragingR6.restriction (parabolic F K hquad l v)
    (projection F K hquad l v) (diagonalSection F K hquad l v) f

theorem restriction_irr_conjugate (ρ : Irr (hyperbolicGU F K hquad l v))
    (a x : unitaryLevi F K hquad l v) :
    restriction F K hquad l v ρ (a*x*a⁻¹) = restriction F K hquad l v ρ x :=
  FiniteGroupHCAveragingR6.restriction_irr_conj _ _ _ ρ a x

theorem induced_pairing (ρ : Irr (hyperbolicGU F K hquad l v))
    (η : Irr (unitaryLevi F K hquad l v)) :
    characterInnerProduct ρ (inducedCharacterFunction (parabolic F K hquad l v)
      (fun p => η (projection F K hquad l v p))) =
    characterInnerProduct (restriction F K hquad l v ρ) η :=
  FiniteGroupHCAveragingR6.induced_pairing _ _ _ (projection_section F K hquad l v) ρ η

def isotropicLineRestriction (f : hyperbolicGU F K hquad 1 v → ℂ) :
    unitaryLevi F K hquad 1 v → ℂ := restriction F K hquad 1 v f

end Feit.MarkedUnitaryHCOperatorsR6
