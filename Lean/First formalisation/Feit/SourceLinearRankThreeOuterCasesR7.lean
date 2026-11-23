import Feit.SourceLinearOuterCaseAlternativesR7
import Feit.ActualScalarRankThreeResidualR6
import Feit.StandardLinearGraphQuotientR7

/-! The actual rank-three original SL staircase residual branch. Its full
scalar stabilizer is trivial and the original orbit quotient has three points.
The standard graph class is genuinely nontrivial. Either that class is absent
from the WHOLE character-stabilizer image, or an actual corrected graph exchanges
a pair. Both branches give proper SAME-source rational GL/SL subgroups containing
the full projective centralizer. The unequal family is excluded by the actual
rank, not by a chosen case premise. No geometric Levi or induction is claimed.
Source: typea_assembly.tex65--89. -/

noncomputable section
open scoped Classical
namespace Feit.SourceLinearRankThreeOuterCasesR7
open Matrix ActualSourceScalarLabelsR5 FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 NormalizedLinearSourceCharacterInterfaceR6
open ScalarLabelPointExtensionR6 StandardLinearStabilizerImageR7
open ScalarLabelWeightedSupportR6 WeightedScalarStabilizerR6 StaircaseYoungDiagramsR2
open SourceLinearRationalCentralizerR6 FiniteClassicalLangStatementR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan (actualLinearTorusCoordinates F L) U)
  (hn : 0<3) (alpha : LinearScalarLabels F L 3)
  (rho : Irr (Matrix (Fin 3) (Fin 3) F)ˣ) (hrho : rho=U.character 3 hn alpha)
  (chi : Irr (SpecialLinearGroup (Fin 3) F))
  (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup (Fin 3) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin 3))]




include hE2 hrho hchi hsep hGL hKL in
theorem alternatives (hLang : LinearStatement F L)
    (hstairs : ∀o,∃a,alpha.val o=staircase a)
    (hnot : ¬∃c : Lˣ,c∈support (weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha) ∧
      ∀x∈support (weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha),
        c⁻¹*x∈stabilizer (weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha)) :
    projection F (Fin 3) (StandardLinearAutomorphismsR3.graph F (Fin 3))≠1 ∧
    stabilizer (weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha)=⊥ ∧
    Nat.card (ScalarLabelGraphOrbitQuotientR6.Orbit L (scalarFrobenius F L) (commonLevel 3) 3 alpha)=3 ∧
    (
    (projection F (Fin 3) (StandardLinearAutomorphismsR3.graph F (Fin 3))∉image F (Fin 3) chi ∧
      rationalGL F L (commonLevel 3) 3 alpha hn hLang < ⊤ ∧
      rationalSL F L (commonLevel 3) 3 alpha hn hLang < ⊤ ∧
      FullProjectiveCentralizerR6.fullCentralizer F (Fin 3)
        (SourceLinearLangChoiceR6.sourcePoint F L (commonLevel 3) 3 alpha hn hLang) ≤
          rationalGL F L (commonLevel 3) 3 alpha hn hLang) ∨
    (∃g : GeneralLinearGroup (Fin 3) F,
      Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*StandardLinearAutomorphismsR3.graph F (Fin 3)) chi=chi ∧
      ∃z : fixedTorus (scalarFrobenius F L) 1,
        (∀x,pointLabel L (scalarFrobenius F L) (commonLevel 3) 3 alpha (z.val*x⁻¹)=
          pointLabel L (scalarFrobenius F L) (commonLevel 3) 3 alpha x) ∧
        ∃hgraph : ∀x,weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha (z.val*x⁻¹)=
          weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha x,
        ∃a : Lˣ,a∈support (weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha) ∧
          a⁻¹*(z.val*a⁻¹)∉stabilizer (weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha) ∧
          SourceLinearRationalGraphSubgroupR6.subgroupL F L (commonLevel 3) 3 alpha hn hLang z.val hgraph < ⊤ ∧
          SourceLinearRationalGraphSubgroupR6.subgroupM F L (commonLevel 3) 3 alpha hn hLang z.val hgraph < ⊤ ∧
          FullProjectiveCentralizerR6.fullCentralizer F (Fin 3)
            (SourceLinearLangChoiceR6.sourcePoint F L (commonLevel 3) 3 alpha hn hLang) ≤
              SourceLinearRationalGraphSubgroupR6.subgroupL F L (commonLevel 3) 3 alpha hn hLang z.val hgraph)) := by
  refine ⟨StandardLinearGraphQuotientR7.projection_graph_ne_one F (Fin 3) p hKL (by simp),
    ActualScalarRankThreeResidualR6.stabilizer_trivial L (scalarFrobenius F L) (commonLevel 3) alpha hstairs hnot,
    (ActualScalarRankThreeResidualR6.support_and_quotient_card L (scalarFrobenius F L) (commonLevel 3) alpha hstairs hnot).2,?_⟩
  rcases SourceLinearOuterCaseAlternativesR7.alternatives h hb hJordan hGL hsep F L p psi U hE2
    3 hn alpha rho hrho chi hchi hKL (by omega) hLang hstairs hnot with hno | hmove | hunequal
  · exact Or.inl hno
  · exact Or.inr hmove
  · obtain ⟨c0,a,b,hb,hba,hprofile,hstable,hrank⟩ := hunequal
    exact (ActualScalarRankThreeLabelsR6.unequal_impossible L (scalarFrobenius F L)
      (commonLevel 3) alpha a b hb hba hrank).elim

end Feit.SourceLinearRankThreeOuterCasesR7
