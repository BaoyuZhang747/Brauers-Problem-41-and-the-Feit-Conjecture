import Feit.NormalizedUnitarySourceCharacterInterfaceR6
import Feit.SourceScalarTransposeDualityR6
import Feit.GreenAllRankCharactersR6
import Feit.SourcePacketCriterionR6

/-! Exact GU U/E2 root registration2585a7f1; the registered universal input remains explicit.
Original published GU characters and their actual SU constituents, with the
SAME e and psi. The public formula receives the componentwise transpose;
this adapter derives the canonical equality and its self-transpose staircase
specialization. No geometric comparison premise is supplied. -/
noncomputable section
namespace Feit.SourceUnitaryCharacterIdentificationR6
open NormalizedUnitarySourceCharacterInterfaceR6 ActualSourceScalarLabelsR5
open FiniteTorusDualLabelsR3 FiniteUnitaryEigenKernelProfilesR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open GreenAllRankCharactersR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi
    (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)

local notation "alphaW" => ScalarLabelTransposeR6.transpose
  L (inverseFrobenius F L) (commonLevel n) n alpha

local instance finiteGU : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance finiteSU : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hE2 in
theorem published_eq_canonical :
    U.character n hn alpha =
      unitaryFull h hb hJordan hGU F K L hquad e n (unitaryLabelsEquiv F L p psi n alphaW) := by
  rw [SourceScalarTransposeDualityR6.unitary_dual_transpose,
    unitaryFull_pos h hb hJordan hGU F K L hquad e n hn]
  exact character_eq_canonical F K L hquad e p psi h hb hJordan hGU
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U hE2 n hn alpha

include hE2 in
theorem original_eq_canonical (rho : Irr (standardGU F K hquad n))
    (hrho : rho=U.character n hn alpha) :
    rho=unitaryFull h hb hJordan hGU F K L hquad e n (unitaryLabelsEquiv F L p psi n alphaW) :=
  hrho.trans (published_eq_canonical h hb hJordan hGU F K L hquad e hGrove p psi U hE2 n hn alpha)

include hE2 in
theorem original_constituent_iff (rho : Irr (standardGU F K hquad n))
    (hrho : rho=U.character n hn alpha) (chi : Irr (standardSU F K hquad n)) :
    Irr.LiesAbove (toGU F K hquad n) chi rho ↔
      Irr.LiesAbove (toGU F K hquad n) chi
        (unitaryFull h hb hJordan hGU F K L hquad e n (unitaryLabelsEquiv F L p psi n alphaW)) := by
  rw [original_eq_canonical h hb hJordan hGU F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho]

theorem staircase_transpose
    (hstairs : ∀o,∃a,alpha.val o=StaircaseYoungDiagramsR2.staircase a) :
    alphaW=alpha := by
  apply Subtype.ext
  funext o
  obtain ⟨a,ha⟩ := hstairs o
  change (alpha.val o).transpose=alpha.val o
  rw [ha,StaircaseYoungDiagramsR2.staircase_transpose]

include hE2 in
theorem original_staircase_eq (rho : Irr (standardGU F K hquad n))
    (hrho : rho=U.character n hn alpha)
    (hstairs : ∀o,∃a,alpha.val o=StaircaseYoungDiagramsR2.staircase a) :
    rho=SourcePacketCriterionR6.unitaryRho h hb hJordan hGU F K L hquad e n hn p psi alpha := by
  have he := original_eq_canonical h hb hJordan hGU F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho
  rw [staircase_transpose F L n alpha hstairs,
    unitaryFull_pos h hb hJordan hGU F K L hquad e n hn] at he
  exact he

include hE2 in
theorem original_staircase_constituent_iff
    (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
    (hstairs : ∀o,∃a,alpha.val o=StaircaseYoungDiagramsR2.staircase a)
    (chi : Irr (standardSU F K hquad n)) :
    Irr.LiesAbove (toGU F K hquad n) chi rho ↔
      Irr.LiesAbove (toGU F K hquad n) chi
        (SourcePacketCriterionR6.unitaryRho h hb hJordan hGU F K L hquad e n hn p psi alpha) := by
  rw [original_staircase_eq h hb hJordan hGU F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho hstairs]

end Feit.SourceUnitaryCharacterIdentificationR6
