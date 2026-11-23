import Feit.OrdinaryCharacterCoveringR6
import Feit.NormalizedLinearSourceExhaustionR6
import Feit.StaircaseYoungDiagramsR2

/-! Every actual original SL character occurs under a member of the fixed
published GL family. Covering is proved by actual induction; published-map
exhaustion is derived from registered E2 and the existing Green exhaustion.
No caller-supplied source label, covering character or comparison is needed.
The final alternative records the actual staircase/nonstaircase split. -/

noncomputable section
namespace Feit.SourceLinearConstituentParametrizationR6
open NormalizedLinearSourceCharacterInterfaceR6 ActualSourceScalarLabelsR5
open StaircaseYoungDiagramsR2

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hEx : FullGreenFormulaClassificationInputR5.LinearCharacterExhaustionInput h hb hJordan hGL)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan
    (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 0<n)

include hGL hEx hE2

theorem exists_source_parameters (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)) :
    ∃ alpha : LinearScalarLabels F L n,
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi (U.character n hn alpha) := by
  obtain ⟨rho,hrho⟩ := OrdinaryCharacterCoveringR6.exists_above
    Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.toGL_injective chi
  obtain ⟨alpha,ha⟩ := NormalizedLinearSourceExhaustionR6.surjective
    F L p psi h hb hJordan hGL hEx (actualLinearTorusCoordinates F L) U hE2 n hn rho
  exact ⟨alpha,by simpa only [ha] using hrho⟩

theorem exists_source_shape_cases (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)) :
    ∃ alpha : LinearScalarLabels F L n,
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi (U.character n hn alpha) ∧
      ((∀o,∃a,alpha.val o=staircase a) ∨ (∃o,∀a,alpha.val o≠staircase a)) := by
  classical
  obtain ⟨alpha,ha⟩ := exists_source_parameters F L p psi h hb hJordan hGL hEx U hE2 n hn chi
  refine ⟨alpha,ha,?_⟩
  by_cases hs : ∀o,∃a,alpha.val o=staircase a
  · exact Or.inl hs
  · right
    push_neg at hs
    exact hs

end Feit.SourceLinearConstituentParametrizationR6
