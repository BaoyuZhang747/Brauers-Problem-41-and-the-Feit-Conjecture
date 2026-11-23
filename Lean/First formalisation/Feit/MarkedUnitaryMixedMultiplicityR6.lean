import Feit.MarkedUnitaryMixedVectorR6
import Feit.MarkedUnitaryMixedSourceCoordinatesR6
import Feit.UnitaryMixedHCPairingR6
import Feit.OrdinaryInductionSignR6

/-! Multiplicity one for the same original marked GU character in actual
mixed parabolic induction. All torus, polynomial and target comparisons
are derived, and actual ordinary positivity removes the explicit signs.
The registered pure and mixed universal HC identities remain explicit. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryMixedMultiplicityR6
open UnitaryCommonSchurLabelsR6 UnitaryCommonCharacterCoordinatesR6
open FiniteTorusDualLabelsR3 ActualSourceScalarLabelsR5
open FiniteUnitaryEigenKernelProfilesR3 MarkedScalarLabelsR6
open CenteredStandardUnitaryGroupR3 MarkedUnitaryParabolicSupplementR6
open MarkedUnitaryRetainedLiftR6 MarkedUnitaryStandardHCR6

private theorem sign_sq (r : ℕ) : ((-1:ℂ)^r)^2=1 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  simp

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)
  (hocc : ∃o,lam.val o=Lambda)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (hPure : UnitaryPureHCStatementR6.PureInductionStatement F K L hquad e p psi h hb ht hJordan hGL hGU)
  (hMixed : UnitaryMixedHCOperatorStatementR6.MixedInductionStatement F K L hquad e p psi h hb ht hJordan hGL hGU)
local notation "phi" => inverseFrobenius F L
local notation "l" => outsideRank L phi (commonLevel n) n Lambda lam
local notation "v" => middleRank L phi (commonLevel n) n Lambda mu lam
local notation "N" => 2*l+v
local notation "alpha" => MarkedQuadraticOutsideLabelsR6.outsideDualLabel F K L hquad e p psi n Lambda mu lam hdom
local notation "beta" => MarkedLowerDualLabelsR6.Unitary.middle F L p psi n Lambda mu lam hdom
local notation "rho" => MarkedUnitaryDomainReturnsR6.standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom
local notation "Psi" => MarkedUnitaryLeviCharactersR6.leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom
local notation "ind" => inducedCharacterFunction (standardParabolic F K hquad l v)
  (fun g => Psi (standardProjection F K hquad l v g))
local notation "i" => MarkedUnitaryMixedCoefficientR6.upperIndex F L n Lambda mu lam hdom

local instance finiteAmbient (r : ℕ) : Finite (standardGU F K hquad r) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem upper_character :
    character F K L hquad e p psi h hb hJordan hGU N N le_rfl i=rho := by
  unfold character
  rw [MarkedUnitaryMixedCoefficientR6.upperIndex_label F L n Lambda mu lam hdom p psi]
  exact MarkedUnitaryMixedSourceCoordinatesR6.upperCharacter F K L hquad e p psi h hb hJordan hGU
    n Lambda mu lam hdom

include hocc hsep hPure hMixed in
theorem pairing_index (j : Index F L N N) :
    characterInnerProduct (character F K L hquad e p psi h hb hJordan hGU N N le_rfl j) ind =
      sign F L p psi N N le_rfl j *
      (((-1:ℂ)^l * (-1:ℂ)^FiniteDualSchurPolynomialsR3.unitarySignExponent F L v beta) *
        (basis F L h hb ht N N).repr
          (MarkedUnitaryMixedCoefficientR6.markedVector F L n Lambda mu lam hdom) j) := by
  rw [MarkedUnitaryMixedSourceCoordinatesR6.induced_original F K L hquad e p psi h hb hJordan hGL hGU
    n Lambda mu lam hdom]
  rw [UnitaryMixedHCPairingR6.pairing_index F K L hquad e p psi h hb ht hJordan hGL hGU hsep hMixed
    l v (outsideRank_pos L phi (commonLevel n) n Lambda lam hocc) alpha beta j]
  rw [MarkedUnitaryMixedVectorR6.mixedVector_eq F K L hquad e p psi n Lambda mu lam hdom
    h hb ht hJordan hGL hGU hsep hPure (outsideRank_pos L phi (commonLevel n) n Lambda lam hocc)]
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul]

include hocc hsep hPure hMixed in
theorem original_pairing_one
    (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput)
    (hmn : FiniteSchurBranchingInputR6.TwoHookMurnaghanNakayamaInput) :
    characterInnerProduct (rho : _ → ℂ) ind=1 := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  apply OrdinaryInductionSignR6.pairing_one_of_square_one
    (standardParabolic F K hquad l v) (standardProjection F K hquad l v) rho Psi
  have hv := pairing_index F K L hquad e p psi n Lambda mu lam hdom hocc
    h hb ht hJordan hGL hGU hsep hPure hMixed i
  rw [upper_character F K L hquad e p psi n Lambda mu lam hdom h hb hJordan hGU] at hv
  have hs : (sign F L p psi N N le_rfl i)^2=1 := by
    simpa only [pow_two] using sign_square F L p psi N N le_rfl i
  rw [hv,mul_pow,mul_pow,mul_pow,hs,sign_sq,sign_sq,
    MarkedUnitaryMixedCoefficientR6.coefficient_sq F L n Lambda mu lam hdom h hb ht hpieri hmn]
  norm_num

end Feit.MarkedUnitaryMixedMultiplicityR6
