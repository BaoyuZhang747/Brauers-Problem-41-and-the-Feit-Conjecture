import Feit.MarkedUnitaryPureCoefficientR6
import Feit.MarkedUnitaryPureOutsideR6
import Feit.UnitaryPureHCExpansionR6
import Feit.OrdinaryInductionSignR6

/-! Actual original marked pure unitary HC multiplicity one. The literal
fold's signed coefficient has square one, the registered pure HC identity
and canonical irreducible orthogonality give the actual ordinary pairing,
and positivity of actual induced representations determines its sign.
No coefficient, sign, positivity, or desired multiplicity premise is supplied.
The scope has actual middle rank zero; mixed GU factors are not covered. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryPureMultiplicityR6
open UnitaryPureHCLabelsR6 UnitaryPureHCStatementR6 MarkedUnitaryPureFoldR6
open CenteredStandardUnitaryGroupR3 MarkedUnitaryParabolicSupplementR6 MarkedUnitaryStandardHCR6
open ActualSourceScalarLabelsR5 YoungDiagramRemovableDominoR6 FiniteUnitaryEigenKernelProfilesR3

private theorem sign_square (m : ℕ) : ((-1:ℂ)^m)^2=1 := by
  rw [← pow_mul,Nat.mul_comm m 2,pow_mul]
  simp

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

include hl hpieri hmn hHC hsep in
theorem original_pairing_one :
    characterInnerProduct
      (GreenAllRankCharactersR6.unitaryFull h hb hJordan hGU F K L hquad e (2*l)
        (unitaryLabelsEquiv F L p psi (2*l) lam) : _ → ℂ)
      (inducedCharacterFunction (standardParabolic F K hquad l 0)
        (inflated F K L hquad e h hb hJordan hGL l
          (outsideLabel F K L hquad e p psi l Lambda mu lam hdom hzero)))=1 := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  let alpha := outsideLabel F K L hquad e p psi l Lambda mu lam hdom hzero
  let i := MarkedUnitaryPureUpperLabelR6.targetIndex F L l lam
  let rho := GreenAllRankCharactersR6.unitaryFull h hb hJordan hGU F K L hquad e (2*l)
    (unitaryLabelsEquiv F L p psi (2*l) lam)
  have hh := UnitaryPureHCExpansionR6.pairing_index F K L hquad e p psi h hb ht hJordan
    hGL hGU hsep hHC l hl alpha i
  have htarget : upperCharacter F K L hquad e p psi h hb hJordan hGU l i=rho := by
    unfold upperCharacter i rho
    rw [MarkedUnitaryPureUpperLabelR6.upperLabel_target F L l lam p psi]
  rw [htarget] at hh
  have hc : (coefficient F K L hquad e p psi h hb ht l alpha i)^2=1 :=
    MarkedUnitaryPureCoefficientR6.coefficient_sq F K L hquad e p psi l
      Lambda mu lam hdom hzero h hb ht hpieri hmn
  have hs : (canonicalSign F L p psi l i)^2=1 := sign_square _
  have hsq : (characterInnerProduct (rho : _ → ℂ)
      (inducedCharacterFunction (standardParabolic F K hquad l 0)
        (inflated F K L hquad e h hb hJordan hGL l alpha)))^2=1 := by
    rw [hh,mul_pow,mul_pow,sign_square,hs,hc]
    simp
  let pi : standardParabolic F K hquad l 0 →* (Matrix (Fin l) (Fin l) K)ˣ :=
    (MonoidHom.fst _ _).comp (factorsProjection F K hquad l 0)
  have hinfl : inflated F K L hquad e h hb hJordan hGL l alpha=
      fun q => lowerCharacter F K L hquad e h hb hJordan hGL l alpha (pi q) := by
    funext q
    exact inflated_apply F K L hquad e h hb hJordan hGL l alpha q
  rw [hinfl] at hsq ⊢
  exact OrdinaryInductionSignR6.pairing_one_of_square_one
    (standardParabolic F K hquad l 0) pi rho
    (lowerCharacter F K L hquad e h hb hJordan hGL l alpha) hsq

include hl hpieri hmn hHC hsep in
theorem original_outside_pairing_one :
    characterInnerProduct
      (GreenAllRankCharactersR6.unitaryFull h hb hJordan hGU F K L hquad e (2*l)
        (unitaryLabelsEquiv F L p psi (2*l) lam) : _ → ℂ)
      (inducedCharacterFunction (standardParabolic F K hquad l 0)
        (inflated F K L hquad e h hb hJordan hGL l
          (cast (congrArg (fun r => LowerLabel F K L hquad e r)
            (outsideRank_eq F L l Lambda mu lam hdom hzero))
            (MarkedQuadraticOutsideLabelsR6.outsideDualLabel F K L hquad e p psi
              (2*l) Lambda mu lam hdom))))=1 := by
  simpa only [MarkedUnitaryPureOutsideR6.outsideLabel_eq_original] using
    original_pairing_one F K L hquad e p psi l hl Lambda mu lam hdom hzero
      h hb ht hpieri hmn hJordan hGL hGU hsep hHC

end Feit.MarkedUnitaryPureMultiplicityR6
