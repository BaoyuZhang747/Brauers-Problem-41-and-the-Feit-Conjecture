import Feit.MarkedUnitaryKernelCoordinatesR6
import Feit.MarkedUnitaryStandardPacketGeometryR6
import Feit.OrdinaryIntersectionPacketCovarianceR6

/-! The original standard SU pullback of the actual kernel intersection
inflation is exactly the same original inflated Levi character. No character
comparison, HC multiplicity or packet selection is assumed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryKernelInflationR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open MarkedUnitaryParabolicSupplementR6 MarkedUnitarySpecialNormalizerR6
open MarkedUnitaryLeviFactorsR6 MarkedUnitaryDeterminantR6
open MarkedUnitaryStandardPacketGeometryR6 MarkedUnitaryKernelCoordinatesR6
open OrdinaryIntersectionPacketCovarianceR6 OrdinarySurjectiveInflationR6

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

local instance finiteGU : Finite (standardGU F K hquad (2*l+v)) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance finiteLevi : Finite (unitaryLevi F K hquad l v) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem original_inflated (beta : Irr (leviSpecial F K hquad l v)) :
    originalLowerCharacter F K hquad l v
      (inflatedCharacter (standardParabolic F K hquad l v) (MarkedUnitaryStandardPacketGeometryR6.special F K hquad l v)
        (leviSpecial F K hquad l v) (lowerProjection F K hquad l v)
        (lowerProjection_surjective F K hquad l v) beta) =
      MarkedUnitaryOriginalPacketR6.originalInflated F K hquad l v beta := by
  apply Irr.ext
  intro u
  rw [originalLowerCharacter_apply,MarkedUnitaryOriginalPacketR6.originalInflated_apply]
  unfold inflatedCharacter
  rw [VirtualFiberProduct.pullbackIrr_apply,inflate_apply]
  apply congrArg beta
  apply Subtype.ext
  rfl

end Feit.MarkedUnitaryKernelInflationR6