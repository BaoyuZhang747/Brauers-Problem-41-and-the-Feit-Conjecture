import Feit.MarkedUnitaryPureMultiplicityR6
import Feit.MarkedUnitaryPureTwistCoefficientR6

/-! Every determinant twist of the actual original marked pure GU character
has multiplicity one precisely when it fixes that character, and otherwise
zero, in the same actual induced outside character. The literal pure HC
identity is the registered old input; all coefficient and sign conclusions
are proved. No mixed positive-rank middle GU factor is asserted. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryPureHCTwistsR6
open UnitaryPureHCLabelsR6 UnitaryPureHCStatementR6 MarkedUnitaryPureFoldR6
open UnitaryPureHCScalarActionR6
open CenteredStandardUnitaryGroupR3 CenteredUnitaryScalarCentralizerR3
open MarkedUnitaryParabolicSupplementR6 MarkedUnitaryStandardHCR6
open StandardUnitaryDeterminantQuotientR3 DeterminantTorusCharactersR5
open ActualSourceScalarLabelsR5 YoungDiagramRemovableDominoR6 FiniteUnitaryEigenKernelProfilesR3
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (l : ℕ) (hl : 0<l)
  (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L (2*l))
  (hdom : RemovableDomino Lambda mu)
  (hzero : MarkedScalarLabelsR6.middleRank L (inverseFrobenius F L)
    (FiniteTorusDualLabelsR3.commonLevel (2*l)) (2*l) Lambda mu lam=0)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput)
  (hmn : FiniteSchurBranchingInputR6.TwoHookMurnaghanNakayamaInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (hHC : PureInductionStatement F K L hquad e p psi h hb ht hJordan hGL hGU)

local instance finiteAmbient (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local notation "rho" => GreenAllRankCharactersR6.unitaryFull h hb hJordan hGU F K L hquad e (2*l)
  (unitaryLabelsEquiv F L p psi (2*l) lam)
local notation "alpha" => outsideLabel F K L hquad e p psi l Lambda mu lam hdom hzero
local notation "i" => MarkedUnitaryPureUpperLabelR6.targetIndex F L l lam
local notation "ind" => inducedCharacterFunction (standardParabolic F K hquad l 0)
  (inflated F K L hquad e h hb hJordan hGL l alpha)

include hl hpieri hmn hHC hsep in
theorem scalar_pairing (c : fixedTorus (inverseFrobenius F L) 1) :
    characterInnerProduct
      ((rho).twist (unitaryLine F K L hquad e (2*l)
        (unitaryPairing F L p psi 1 Nat.one_pos c)) : _ → ℂ) ind =
      if (rho).twist (unitaryLine F K L hquad e (2*l)
        (unitaryPairing F L p psi 1 Nat.one_pos c))=rho then 1 else 0 := by
  let j := scalarIndex F L p psi l c i
  let line := unitaryLine F K L hquad e (2*l) (unitaryPairing F L p psi 1 Nat.one_pos c)
  have htarg : upperCharacter F K L hquad e p psi h hb hJordan hGU l i=rho := by
    unfold upperCharacter
    rw [MarkedUnitaryPureUpperLabelR6.upperLabel_target F L l lam p psi]
  have htw : upperCharacter F K L hquad e p psi h hb hJordan hGU l j=(rho).twist line := by
    unfold upperCharacter j
    rw [upperLabel_scalar,MarkedUnitaryPureUpperLabelR6.upperLabel_target,
      GreenAllRankActionsR6.unitaryFull_twist]
    rfl
  by_cases he : (rho).twist line=rho
  · rw [if_pos he,he]
    exact MarkedUnitaryPureMultiplicityR6.original_pairing_one F K L hquad e p psi l hl
      Lambda mu lam hdom hzero h hb ht hpieri hmn hJordan hGL hGU hsep hHC
  · rw [if_neg he]
    have hne : upperLabel F L p psi l j≠upperLabel F L p psi l i := by
      intro hv
      apply he
      rw [← htw,← htarg]
      exact congrArg (GreenAllRankCharactersR6.unitaryFull h hb hJordan hGU F K L hquad e (2*l)) hv
    have hz := MarkedUnitaryPureTwistCoefficientR6.scalar_coefficient_zero F K L hquad e
      p psi l Lambda mu lam hdom hzero h hb ht c hne
    have hv := UnitaryPureHCExpansionR6.pairing_index F K L hquad e p psi h hb ht hJordan
      hGL hGU hsep hHC l hl alpha j
    rw [htw,hz,mul_zero] at hv
    exact hv

include hl hpieri hmn hHC hsep in
theorem determinant_twist_pairing (ell : Characters (inverseFrobenius F L) 1 ℂ) :
    characterInnerProduct ((rho).twist (unitaryLine F K L hquad e (2*l) ell) : _ → ℂ) ind =
      if (rho).twist (unitaryLine F K L hquad e (2*l) ell)=rho then 1 else 0 := by
  obtain ⟨c,rfl⟩ := (unitaryPairing F L p psi 1 Nat.one_pos).surjective ell
  exact scalar_pairing F K L hquad e p psi l hl Lambda mu lam hdom hzero
    h hb ht hpieri hmn hJordan hGL hGU hsep hHC c

include hl hpieri hmn hHC hsep in
theorem all_determinant_twists (ell : normOneUnits F K hquad →* ℂˣ) :
    characterInnerProduct
      ((rho).twist (ell.comp (determinantHom F K hquad (2*l))) : _ → ℂ) ind =
      if (rho).twist (ell.comp (determinantHom F K hquad (2*l)))=rho then 1 else 0 := by
  have hline : unitaryLine F K L hquad e (2*l)
      ((unitaryCharactersEquiv F K L hquad e).symm ell)=
        ell.comp (determinantHom F K hquad (2*l)) := by
    change ((unitaryCharactersEquiv F K L hquad e)
      ((unitaryCharactersEquiv F K L hquad e).symm ell)).comp _=_
    rw [MulEquiv.apply_symm_apply]
  simpa only [hline] using determinant_twist_pairing F K L hquad e p psi l hl
    Lambda mu lam hdom hzero h hb ht hpieri hmn hJordan hGL hGU hsep hHC
    ((unitaryCharactersEquiv F K L hquad e).symm ell)

end Feit.MarkedUnitaryPureHCTwistsR6
