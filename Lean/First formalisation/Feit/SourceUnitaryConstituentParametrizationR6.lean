import Feit.OrdinaryCharacterCoveringR6
import Feit.NormalizedUnitarySourceExhaustionR6
import Feit.UnitaryDeterminantRestrictionR4
import Feit.StaircaseYoungDiagramsR2

/-! Original constituent parametrization under the registered GU U/E2
contract2585a7f1 and actual covering/exhaustion proofs. Every actual original SU character lies
under a member of the fixed published GU family at the SAME e and psi.
Actual covering is constructed by induction; source-map exhaustion is
derived from existing registered full Green exhaustion and universal E2.
No chosen ambient rho, source label, comparison or shape case is supplied. -/

noncomputable section
namespace Feit.SourceUnitaryConstituentParametrizationR6
open NormalizedUnitarySourceCharacterInterfaceR6 ActualSourceScalarLabelsR5
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StaircaseYoungDiagramsR2

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hEx : FullGreenFormulaClassificationInputR5.UnitaryCharacterExhaustionInput h hb hJordan hGU)
  (U : UnitarySourceMap F K L hquad e p psi
    (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n)

local instance finiteGU : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance finiteSU : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hGU hEx hE2

theorem exists_source_parameters (chi : Irr (standardSU F K hquad n)) :
    ∃ alpha : UnitaryScalarLabels F L n,
      Irr.LiesAbove (toGU F K hquad n) chi (U.character n hn alpha) := by
  obtain ⟨rho,hrho⟩ := OrdinaryCharacterCoveringR6.exists_above
    (toGU F K hquad n) (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad n) chi
  obtain ⟨alpha,ha⟩ := NormalizedUnitarySourceExhaustionR6.surjective
    F K L hquad e p psi h hb hJordan hGU hEx
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U hE2 n hn rho
  exact ⟨alpha,by simpa only [ha] using hrho⟩

theorem exists_source_shape_cases (chi : Irr (standardSU F K hquad n)) :
    ∃ alpha : UnitaryScalarLabels F L n,
      Irr.LiesAbove (toGU F K hquad n) chi (U.character n hn alpha) ∧
      ((∀o,∃a,alpha.val o=staircase a) ∨ (∃o,∀a,alpha.val o≠staircase a)) := by
  classical
  obtain ⟨alpha,ha⟩ := exists_source_parameters
    F K L hquad e hGrove p psi h hb hJordan hGU hEx U hE2 n hn chi
  refine ⟨alpha,ha,?_⟩
  by_cases hs : ∀o,∃a,alpha.val o=staircase a
  · exact Or.inl hs
  · right
    push_neg at hs
    exact hs

end Feit.SourceUnitaryConstituentParametrizationR6
