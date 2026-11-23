import Feit.MarkedUnitaryMixedCoefficientR6
import Feit.MarkedCommonMiddleProductR6
import Feit.MarkedUnitaryOutsideFoldPointsR6
import Feit.MarkedUnitaryMiddleCoordinatesR6

/-! The actual mixed operator vector for the original marked outside and
middle characters is the genuine marked polynomial, with both canonical
signs retained. Original same-psi lower labels and all period/rank transports
are proved internally. The only HC input used here is the registered pure
operator identity; no coefficient or comparison premise is present. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryMixedVectorR6
open UnitaryCommonSchurLabelsR6 UnitaryCommonCharacterCoordinatesR6
open FiniteTorusDualLabelsR3 ActualSourceScalarLabelsR5
open FiniteUnitaryEigenKernelProfilesR3 MarkedScalarLabelsR6

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (hPure : UnitaryPureHCStatementR6.PureInductionStatement F K L hquad e p psi h hb ht hJordan hGL hGU)
local notation "phi" => inverseFrobenius F L
local notation "l" => outsideRank L phi (commonLevel n) n Lambda lam
local notation "v" => middleRank L phi (commonLevel n) n Lambda mu lam
local notation "N" => 2*l+v
local notation "hn" => (le_of_eq (rank_balance L phi (commonLevel n) n Lambda mu lam hdom))
local notation "alpha" => MarkedQuadraticOutsideLabelsR6.outsideDualLabel F K L hquad e p psi n Lambda mu lam hdom
local notation "beta" => MarkedLowerDualLabelsR6.Unitary.middle F L p psi n Lambda mu lam hdom

include hsep hPure in
theorem mixedVector_eq (hl : 0<outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam) :
    UnitaryMixedHCOperatorStatementR6.mixedVector F K L hquad e p psi h hb ht hJordan hGL hGU
      l v alpha beta =
    ((-1:ℂ)^l * (-1:ℂ)^FiniteDualSchurPolynomialsR3.unitarySignExponent F L v beta) •
      MarkedUnitaryMixedCoefficientR6.markedVector F L n Lambda mu lam hdom := by
  rw [UnitaryMixedPureCoordinateExpansionR6.mixedVector_eq F K L hquad e p psi h hb ht
    hJordan hGL hGU hsep hPure l v hl alpha beta]
  congr 1
  apply Subtype.ext
  rw [MultialphabetSymmetricMultiplicationR6.mul_val,
    UnitaryCommonFoldPolynomialR6.commonFold_val F K L hquad e p psi l alpha h hb ht v,
    MarkedUnitaryOutsideFoldPointsR6.foldPolynomial_original F K L hquad e p psi N n hn Lambda mu lam hdom]
  unfold UnitaryMixedPureCoordinateExpansionR6.middleIndex
  rw [MarkedUnitaryMiddleCoordinatesR6.basis_middle F L p psi N n hn Lambda mu lam hdom h hb ht]
  rw [MarkedCommonMiddleProductR6.middle_product L phi (commonLevel n) (period N) n
    (factorial_dvd_period N n hn) Lambda mu lam hdom ℂ N]
  rw [MarkedUnitaryMixedCoefficientR6.markedVector_val,
    MarkedUnitaryCommonCoefficientR6.markedVector_val]
  rfl

end Feit.MarkedUnitaryMixedVectorR6
