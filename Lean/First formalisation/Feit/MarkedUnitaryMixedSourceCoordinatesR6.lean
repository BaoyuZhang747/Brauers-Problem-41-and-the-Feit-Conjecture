import Feit.UnitaryMixedHCOperatorStatementR6
import Feit.MarkedUnitaryDomainReturnsR6

/-! Exact original marked source characters in the mixed GU operator.
Both original own-rank lower labels, the actual paired Levi projection,
and the same original upper character are retained. The rank comparison
is the proved marked rank balance. There is no HC, coefficient, or character
comparison premise, and no restriction on the middle rank. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.MarkedUnitaryMixedSourceCoordinatesR6
open CenteredStandardUnitaryGroupR3 MarkedUnitaryParabolicSupplementR6
open MarkedUnitaryRetainedLiftR6 MarkedUnitaryLeviCharactersR6
open MarkedUnitaryDomainReturnsR6 MarkedUnitaryStandardHCR6
open FiniteTorusDualLabelsR3 FiniteUnitaryEigenKernelProfilesR3
open ActualSourceScalarLabelsR5 MarkedScalarLabelsR6

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)

local instance finiteAmbient (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem unitaryFull_rank {a b : ℕ} (hab : a=b) (alpha : UnitaryLabels F L b) :
    GreenAllRankCharactersR6.unitaryFull h hb hJordan hGU F K L hquad e a
      (cast (congrArg (UnitaryLabels F L) hab.symm) alpha) =
    VirtualFiberProduct.pullbackIrr (MarkedUnitaryPacketReturnsR6.rankEquiv F K hquad hab)
      (GreenAllRankCharactersR6.unitaryFull h hb hJordan hGU F K L hquad e b alpha) := by
  subst b
  apply Irr.ext
  intro g
  rw [VirtualFiberProduct.pullbackIrr_apply]
  rfl

theorem unitaryLabelsEquiv_rank {a b : ℕ} (hab : a=b) (lam : UnitaryScalarLabels F L a) :
    cast (congrArg (UnitaryLabels F L) hab) (unitaryLabelsEquiv F L p psi a lam) =
      unitaryLabelsEquiv F L p psi b
        (cast (congrArg (UnitaryScalarLabels F L) hab) lam) := by
  subst b
  rfl

variable (n : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "l" => outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam
local notation "v" => middleRank L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam
local notation "balance" => rank_balance L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam hdom
local notation "alpha" => MarkedQuadraticOutsideLabelsR6.outsideDualLabel F K L hquad e p psi n Lambda mu lam hdom
local notation "beta" => MarkedLowerDualLabelsR6.Unitary.middle F L p psi n Lambda mu lam hdom
local notation "Psi" => leviCharacter h hb hJordan hGL hGU F K L hquad e p psi n Lambda mu lam hdom

theorem outside_character :
    outsideCharacter h hb hJordan hGL F K L hquad e p psi n Lambda mu lam hdom =
      UnitaryPureHCStatementR6.lowerCharacter F K L hquad e h hb hJordan hGL l alpha := rfl

theorem middle_character :
    middleCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom =
      UnitaryMixedHCOperatorStatementR6.middleCharacter F K L hquad e h hb hJordan hGU v beta := rfl

theorem inflated_original (g : standardParabolic F K hquad l v) :
    Psi (standardProjection F K hquad l v g) =
      UnitaryMixedHCOperatorStatementR6.inflated F K L hquad e h hb hJordan hGL hGU
        l v alpha beta g := by
  rw [leviCharacter_apply]
  rfl

theorem induced_original :
    inducedCharacterFunction (standardParabolic F K hquad l v)
      (fun g => Psi (standardProjection F K hquad l v g)) =
    inducedCharacterFunction (standardParabolic F K hquad l v)
      (UnitaryMixedHCOperatorStatementR6.inflated F K L hquad e h hb hJordan hGL hGU
        l v alpha beta) := by
  rw [funext (inflated_original F K L hquad e p psi h hb hJordan hGL hGU n Lambda mu lam hdom)]

def upperLabel : UnitaryLabels F L (2*l+v) :=
  cast (congrArg (UnitaryLabels F L) balance) (unitaryLabelsEquiv F L p psi n lam)

theorem upperLabel_eq_scalar :
    upperLabel F L p psi n Lambda mu lam hdom =
      unitaryLabelsEquiv F L p psi (2*l+v)
        (cast (congrArg (UnitaryScalarLabels F L) balance) lam) :=
  unitaryLabelsEquiv_rank F L p psi balance lam

theorem upperCharacter :
    GreenAllRankCharactersR6.unitaryFull h hb hJordan hGU F K L hquad e (2*l+v)
      (upperLabel F L p psi n Lambda mu lam hdom) =
      standardCharacter h hb hJordan hGU F K L hquad e p psi n Lambda mu lam hdom :=
  unitaryFull_rank F K L hquad e h hb hJordan hGU (Eq.symm balance) _

end Feit.MarkedUnitaryMixedSourceCoordinatesR6
