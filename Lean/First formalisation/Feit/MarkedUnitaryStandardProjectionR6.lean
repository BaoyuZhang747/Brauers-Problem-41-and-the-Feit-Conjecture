import Feit.MarkedUnitaryStandardActionsR6
import Feit.MarkedUnitaryStandardLowerProjectionR6
import Feit.MarkedUnitaryPacketCovarianceR6

/-! The transported standard GU coefficient action has exactly the raw
coefficient action on the paired Levi quotient, with the same projection. -/

noncomputable section
namespace Feit.MarkedUnitaryStandardProjectionR6
open MarkedUnitaryHyperbolicFormR6 MarkedUnitaryLeviFactorsR6
open MarkedUnitaryRetainedLiftR6 MarkedUnitaryParabolicSupplementR6
open MarkedUnitaryStandardAutomorphismsR6 MarkedUnitaryStandardActionsR6
open MarkedUnitaryStandardLowerProjectionR6 MatrixGraphFrobeniusR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ) (τ : K ≃+* K)

def flagAction : MulAut (MarkedUnitaryFlagR6.parabolic F K hquad l v) :=
  MarkedUnitaryPacketCovarianceR6.parabolicAutomorphism F K hquad l v (coefficients τ)
    (MarkedUnitaryAutomorphismsR6.coefficients_parabolic_iff F K hquad l v τ)

def coefficientParabolic : MulAut (standardParabolic F K hquad l v) :=
  ((standardToFlag F K hquad l v).trans (flagAction F K hquad l v τ)).trans
    (standardToFlag F K hquad l v).symm

def coefficientLevi : MulAut (unitaryLevi F K hquad l v) :=
  MarkedUnitaryPacketCovarianceR6.leviAutomorphism F K hquad l v (coefficients τ)
    (MarkedUnitaryAutomorphismsR6.coefficients_levi_iff F K hquad l v τ)

theorem coefficientLevi_val (g : unitaryLevi F K hquad l v) :
    (coefficientLevi F K hquad l v τ g).val=coefficients τ g.val := rfl

theorem coefficientParabolic_val (g : standardParabolic F K hquad l v) :
    (coefficientParabolic F K hquad l v τ g).val=standardAutomorphism F K hquad l v τ g.val := by
  obtain ⟨u,rfl⟩ := (standardToFlag F K hquad l v).symm.surjective g
  change ((standardToFlag F K hquad l v).symm
    (flagAction F K hquad l v τ ((standardToFlag F K hquad l v)
      ((standardToFlag F K hquad l v).symm u)))).val=_
  rw [MulEquiv.apply_symm_apply,standardToFlag_symm_val,standardToFlag_symm_val,standard_apply]
  rfl

theorem projection_square (g : standardParabolic F K hquad l v) :
    standardProjection F K hquad l v (coefficientParabolic F K hquad l v τ g)=
      coefficientLevi F K hquad l v τ (standardProjection F K hquad l v g) := by
  change MarkedUnitaryParabolicProjectionR6.leviProjection F K hquad l v
    (standardToFlag F K hquad l v ((standardToFlag F K hquad l v).symm
      (flagAction F K hquad l v τ (standardToFlag F K hquad l v g))))=_
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  exact MarkedProjectionAutomorphismsR6.unitary_coefficients F K hquad l v τ
    (standardToFlag F K hquad l v g)

end Feit.MarkedUnitaryStandardProjectionR6
