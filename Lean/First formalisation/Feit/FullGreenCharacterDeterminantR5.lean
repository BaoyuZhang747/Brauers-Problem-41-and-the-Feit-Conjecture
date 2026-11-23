import Feit.FiniteDualGreenDeterminantR5
import Feit.FullGreenFormulaCharactersR4
import Feit.DeterminantTorusCharactersR5

/-! Determinant twisting of the actual irreducible GL/GU characters.
Actual polynomial and matrix determinant covariance has already been proved.
The original existence-only full Green comparison identifies its formula
with an actual Irr, and extensionality proves the determinant-line equality.
No covariance, parameter injectivity, selftwist classification, or new
published mathematical input is assumed. -/

noncomputable section
namespace Feit.FullGreenCharacterDeterminantR5
open FullGreenCharacterFormulaInputR4 FullGreenFormulaCharactersR4
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3 FiniteTorusDualLabelsR3
open FiniteTorusDeterminantLabelsR5 FiniteDualGreenDeterminantR5
open DeterminantTorusCharactersR5 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 NilpotentJordanBasisInputR3
open CenteredStandardUnitaryGroupR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (hn : 0 < n) (ell : Characters (scalarFrobenius F L) 1 ℂ)
  (lam : LinearLabels F L n)

theorem linearCharacter_twist_apply (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    linearCharacter h hb hJordan hGL F L n hn (linearLabels F L n ell lam) g =
      (linearLine F L (Fin n) ell g : ℂ) *
        linearCharacter h hb hJordan hGL F L n hn lam g :=
  linearValueN_twist h hb F L hJordan n ell lam g

theorem linearCharacter_twist :
    linearCharacter h hb hJordan hGL F L n hn (linearLabels F L n ell lam) =
      (linearCharacter h hb hJordan hGL F L n hn lam).twist
        (linearLine F L (Fin n) ell) := by
  apply Irr.ext
  intro g
  rw [Irr.twist_apply]
  exact linearCharacter_twist_apply h hb hJordan hGL F L n hn ell lam g

end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (n : ℕ) (hn : 0 < n) (ell : Characters (inverseFrobenius F L) 1 ℂ)
  (lam : UnitaryLabels F L n)

theorem unitaryCharacter_twist_apply (g : standardGU F K hquad n) :
    unitaryCharacter h hb hJordan hGU F K L hquad e n hn (unitaryLabels F L n ell lam) g =
      (unitaryLine F K L hquad e n ell g : ℂ) *
        unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam g :=
  unitaryValue_twist h hb F K L hquad e hJordan n ell lam g

theorem unitaryCharacter_twist :
    unitaryCharacter h hb hJordan hGU F K L hquad e n hn (unitaryLabels F L n ell lam) =
      (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam).twist
        (unitaryLine F K L hquad e n ell) := by
  apply Irr.ext
  intro g
  rw [Irr.twist_apply]
  exact unitaryCharacter_twist_apply h hb hJordan hGU F K L hquad e n hn ell lam g

end Unitary
end Feit.FullGreenCharacterDeterminantR5
