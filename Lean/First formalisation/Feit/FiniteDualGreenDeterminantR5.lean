import Feit.FiniteDualDeterminantCoordinatesR5
import Feit.FiniteMatrixDeterminantNormR5
import Feit.FiniteDualGreenMatrixValuesR4

/-! Actual determinant covariance of the full-dual GL/GU matrix formulas.
The proved coordinate multiplier is identified with the literal matrix
determinant by the separately proved canonical primary norm product.
The unitary determinant uses the same explicit embedding e as its formula.
No determinant identity or character covariance is an input. -/

noncomputable section
universe u v w t
namespace Feit.FiniteDualGreenDeterminantR5
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3
open FiniteTorusDeterminantLabelsR5 FiniteDualDeterminantCoordinatesR5
open FiniteMatrixDeterminantNormR5 DeterminantScalarTorusR5
open FiniteDualGreenMatrixValuesR4 FiniteDualGreenCoordinatesR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I]

theorem linearValue_twist (ell : Characters (scalarFrobenius F L) 1 ℂ)
    (lam : LinearLabels F L (Fintype.card I)) (g : (Matrix I I F)ˣ) :
    linearValue h hb F L hJordan (linearLabels F L (Fintype.card I) ell lam) g =
      (ell (linearUnitsEquiv F L (Matrix.GeneralLinearGroup.det g)) : ℂ) *
        linearValue h hb F L hJordan lam g := by
  unfold linearValue
  rw [linearCoordinate_twist, indexNorm, ← linear_determinant_index F L hJordan g]
  exact mul_comm _ _

end Linear

section LinearN
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInput.{0,0})

omit [IsAlgClosed L] in
theorem linearLabels_cast {n m : ℕ} (hnm : n = m)
    (ell : Characters (scalarFrobenius F L) 1 ℂ) (lam : LinearLabels F L n) :
    cast (congrArg (LinearLabels F L) hnm) (linearLabels F L n ell lam) =
      linearLabels F L m ell (cast (congrArg (LinearLabels F L) hnm) lam) := by
  subst m
  rfl

theorem linearValueN_twist (n : ℕ) (ell : Characters (scalarFrobenius F L) 1 ℂ)
    (lam : LinearLabels F L n) (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    linearValueN h hb F L hJordan n (linearLabels F L n ell lam) g =
      (ell (linearUnitsEquiv F L (Matrix.GeneralLinearGroup.det g)) : ℂ) *
        linearValueN h hb F L hJordan n lam g := by
  unfold linearValueN
  rw [linearLabels_cast F L (Fintype.card_fin n).symm]
  exact linearValue_twist h hb F L hJordan ell _ g

end LinearN

section Unitary
open StandardUnitaryDeterminantQuotientR3
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u,u}) (n : ℕ)

theorem unitaryValue_twist (ell : Characters (inverseFrobenius F L) 1 ℂ)
    (lam : UnitaryLabels F L n) (g : standardGU F K hquad n) :
    unitaryValue h hb F K L hquad e hJordan n (unitaryLabels F L n ell lam) g =
      (ell (unitaryUnitsEquiv F L K hquad e (determinantHom F K hquad n g)) : ℂ) *
        unitaryValue h hb F K L hquad e hJordan n lam g := by
  unfold unitaryValue
  rw [unitaryCoordinate_twist, indexNorm,
    ← unitary_determinant_index F K L hquad e hJordan n g]
  exact mul_comm _ _

end Unitary
end Feit.FiniteDualGreenDeterminantR5
