import Feit.SourceOriginalStandardSeriesR8
import Feit.SourceLinearConstituentParametrizationR6
import Feit.SourceUnitaryConstituentParametrizationR6

/-! Actual original character coverage and SAME-source series parameters.
The source label and covering character are obtained from proved induction
and registered published-map exhaustion, then the derived original series
theorem applies to that exact witness. No label or covering premise is given.
The fixed published column/evaluation/source contracts remain explicit. -/

noncomputable section
open scoped Classical
namespace Feit.SourceOriginalSeriesParametrizationR8
open ActualSourceScalarLabelsR5 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3 VirtualFiberProduct
open ClassicalBlockRationalDLInterfaceR7 ClassicalToralDualityEvaluationInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 FiniteClassicalLangStatementR6
open FiniteFrobeniusFixedFieldR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

section Linear
open NormalizedLinearSourceCharacterInterfaceR6
variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan
    (actualLinearTorusCoordinates F L) U)
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hEx : FullGreenFormulaClassificationInputR5.LinearCharacterExhaustionInput h hb hJordan hGL)
  (n : ℕ) (hn : 0<n)
  (V : PublishedSource F L p psi)
  (hEval : ToralDualityEvaluationInput F L p psi V)
  (hColumn : ActualProfileToralColumnInterfaceR8.LinearColumnInput F L p psi V h hb hJordan)

include hE2 hGL hEx hEval hColumn in
theorem linear_all_constituents
    (hConjugacy : RationalSeriesConjugacyInput F L p psi V)
    (hLang : LinearStatement F L)
    (hCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)) :
    ∃alpha : LinearScalarLabels F L n,
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi (U.character n hn alpha) ∧
      pullbackIrr (GeometricSourceStandardRationalR8.linearEquiv F L n hn).symm chi ∈
        series p psi V (GeometricSourceLinearTorusPairR7.datum F L n hn) false
          (GeometricSourceStandardDualR8.linearParameter F L n hn alpha hLang) := by
  obtain ⟨alpha,ha⟩ := SourceLinearConstituentParametrizationR6.exists_source_parameters
    F L p psi h hb hJordan hGL hEx U hE2 n hn chi
  refine ⟨alpha,ha,?_⟩
  exact SourceOriginalStandardSeriesR8.linear_constituent h hb hJordan F L p psi U hE2
    n hn alpha (U.character n hn alpha) rfl V hEval hColumn hConjugacy hLang hCycles chi ha
end Linear

section Unitary
open NormalizedUnitarySourceCharacterInterfaceR6
variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi
    (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hEx : FullGreenFormulaClassificationInputR5.UnitaryCharacterExhaustionInput h hb hJordan hGU)
  (n : ℕ) (hn : 0<n)
  (V : PublishedSource F L p psi)
  (hEval : ToralDualityEvaluationInput F L p psi V)
  (hColumn : ActualProfileToralColumnInterfaceR8.UnitaryColumnInput F L p psi V h hb hJordan K hquad e hGrove)

local instance finiteSU : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hE2 hGU hEx hEval hColumn in
theorem unitary_all_constituents
    (hConjugacy : RationalSeriesConjugacyInput F L p psi V)
    (hLang : UnitaryStatement F L)
    (hCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (hOddCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      UnitaryStatement (field F L r) L)
    (chi : Irr (standardSU F K hquad n)) :
    ∃alpha : UnitaryScalarLabels F L n,
      Irr.LiesAbove (toGU F K hquad n) chi (U.character n hn alpha) ∧
      pullbackIrr (GeometricSourceStandardRationalR8.unitaryEquiv F L n hn K hquad e).symm chi ∈
        series p psi V (GeometricSourceUnitaryTorusPairR8.datum F L n hn) false
          (GeometricSourceStandardDualR8.unitaryParameter F L n hn K hquad e alpha hLang) := by
  obtain ⟨alpha,ha⟩ := SourceUnitaryConstituentParametrizationR6.exists_source_parameters
    F K L hquad e hGrove p psi h hb hJordan hGU hEx U hE2 n hn chi
  refine ⟨alpha,ha,?_⟩
  exact SourceOriginalStandardSeriesR8.unitary_constituent h hb hJordan F L K hquad e hGrove
    p psi U hE2 n hn alpha (U.character n hn alpha) rfl V hEval hColumn
    hConjugacy hLang hCycles hOddCycles chi ha
end Unitary
end Feit.SourceOriginalSeriesParametrizationR8
