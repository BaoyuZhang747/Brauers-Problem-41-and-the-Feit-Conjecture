import Feit.QuadraticOutsidePairingR6
import Feit.MarkedUnitaryDeterminantR6
import Feit.DeterminantTorusCharactersR5

/-! The literal norm-inflated determinant line on the outside GL factor
of the paired unitary Levi. The same original embedding supplies every
scalar coordinate; the middle factor may have rank zero. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryLeviLinesR6
open FiniteTorusCharacterFourierR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteTorusDualOrbitsR3
open FiniteMatrixPrimaryOrbitsR3 QuadraticOutsidePairingR6
open SourceSquaredTorusPairingR6 MarkedUnitaryLeviFactorsR6
open MarkedUnitaryDeterminantR6 DeterminantScalarTorusR5 DeterminantTorusCharactersR5

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

def outsideNormLine (ell : Characters (inverseFrobenius F L) 1 ℂ) : Kˣ →* ℂˣ :=
  ell.comp ((squareNorm (inverseFrobenius F L)).comp (embeddedSquare F K L hquad e))

def leviLine (l v : ℕ) (ell : Characters (inverseFrobenius F L) 1 ℂ) :
    unitaryLevi F K hquad l v →* ℂˣ :=
  determinantLine (leviDet F K hquad l v) (unitaryUnitsEquiv F L K hquad e) ell

theorem scalar_factors (l v : ℕ) (g : unitaryLevi F K hquad l v) :
    unitaryUnitsEquiv F L K hquad e (leviDet F K hquad l v g) =
      squareNorm (inverseFrobenius F L)
        (embeddedSquare F K L hquad e (Matrix.GeneralLinearGroup.det (leviEquiv F K hquad l v g).1)) *
      unitaryUnitsEquiv F L K hquad e
        (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad v (leviEquiv F K hquad l v g).2) := by
  apply Subtype.ext
  rw [unitaryUnitsEquiv_val,Subgroup.coe_mul,squareNorm_embedded,unitaryUnitsEquiv_val]
  apply Units.ext
  change e ((leviDet F K hquad l v g).val:K) =
    e ((Matrix.GeneralLinearGroup.det (leviEquiv F K hquad l v g).1 /
      MarkedUnitaryLeviDeterminantR6.sigmaUnits F K hquad
        (Matrix.GeneralLinearGroup.det (leviEquiv F K hquad l v g).1) : Kˣ):K) *
      e ((StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad v
        (leviEquiv F K hquad l v g).2).val:K)
  rw [leviDet_value]
  have hd := congrArg (fun z : Kˣ => (z:K))
    (MarkedUnitaryLeviDeterminantR6.levi_det F K hquad l v g)
  change g.val.val.det = _ at hd
  rw [hd,Units.val_mul,map_mul]
  rfl

theorem leviLine_factors (l v : ℕ) (ell : Characters (inverseFrobenius F L) 1 ℂ)
    (g : unitaryLevi F K hquad l v) :
    leviLine F K L hquad e l v ell g =
      outsideNormLine F K L hquad e ell (Matrix.GeneralLinearGroup.det (leviEquiv F K hquad l v g).1) *
      unitaryLine F K L hquad e v ell (leviEquiv F K hquad l v g).2 := by
  change ell (unitaryUnitsEquiv F L K hquad e (leviDet F K hquad l v g)) = _
  rw [scalar_factors,map_mul]
  rfl

section QuadraticCoordinates
variable [Finite K] [Algebra K L] [Algebra.IsAlgebraic K L]

def outsideEll (ell : Characters (inverseFrobenius F L) 1 ℂ) :
    Characters (scalarFrobenius K L) 1 ℂ :=
  (outsideNormLine F K L hquad e ell).comp (linearUnitsEquiv K L).symm.toMonoidHom

theorem outsideEll_line (l : ℕ) (ell : Characters (inverseFrobenius F L) 1 ℂ)
    (g : (Matrix (Fin l) (Fin l) K)ˣ) :
    linearLine K L (Fin l) (outsideEll F K L hquad e ell) g =
      outsideNormLine F K L hquad e ell (Matrix.GeneralLinearGroup.det g) := by
  change outsideNormLine F K L hquad e ell
    ((linearUnitsEquiv K L).symm (linearUnitsEquiv K L (Matrix.GeneralLinearGroup.det g))) = _
  rw [MulEquiv.symm_apply_apply]

theorem leviLine_coordinates (l v : ℕ) (ell : Characters (inverseFrobenius F L) 1 ℂ)
    (g : unitaryLevi F K hquad l v) :
    leviLine F K L hquad e l v ell g =
      linearLine K L (Fin l) (outsideEll F K L hquad e ell) (leviEquiv F K hquad l v g).1 *
      unitaryLine F K L hquad e v ell (leviEquiv F K hquad l v g).2 := by
  rw [leviLine_factors,outsideEll_line]
end QuadraticCoordinates

end Feit.MarkedUnitaryLeviLinesR6
