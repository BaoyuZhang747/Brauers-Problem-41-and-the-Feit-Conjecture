import Feit.SourceLinearConstituentParametrizationR6
import Feit.ActualScalarRankThreeResidualR6

/-! Every original rank-three constituent has a fixed-published source label.
The staircase alternatives are derived from its actual total size. In the
non-one-orbit case the full scalar stabilizer is trivial, the actual quotient
has three points, and every genuine corrected graph action exchanges a pair.
No quasi-isolation, pure-graph existence or rational Levi inference is made.
Source: typea_assembly.tex 65--85. -/

noncomputable section
open scoped Classical
namespace Feit.SourceLinearRankThreeResidualR6
open NormalizedLinearSourceCharacterInterfaceR6 ActualSourceScalarLabelsR5
open FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6 WeightedScalarStabilizerR6
open ScalarGraphFixedCosetsR6 StaircaseYoungDiagramsR2
open ScalarLabelProjectiveCentralizerR6 ScalarLabelGraphOrbitQuotientR6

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

local instance torusFintype : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
    (scalarFrobenius F L) (commonLevel 3)) := Fintype.ofFinite _

include hGL hEx hE2

theorem exists_source_rank_three (chi : Irr (Matrix.SpecialLinearGroup (Fin 3) F)) :
    ∃alpha : LinearScalarLabels F L 3,
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi (U.character 3 (by omega) alpha) ∧
      ((∃o,∀a,alpha.val o≠staircase a) ∨
       ((∀o,∃a,alpha.val o=staircase a) ∧
        ((∃c:Lˣ,∀x,pointLabel L (scalarFrobenius F L) (commonLevel 3) 3 alpha x=if x=c then staircase 2 else ⊥) ∨
         (∃a b c:Lˣ,a≠b ∧ a≠c ∧ b≠c ∧ ∀x,
           pointLabel L (scalarFrobenius F L) (commonLevel 3) 3 alpha x=if x=a ∨ x=b ∨ x=c then staircase 1 else ⊥)) ∧
        ((¬∃c,c∈support (weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha) ∧ ∀x∈support (weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha),c⁻¹*x∈stabilizer (weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha)) →
          stabilizer (weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha)=⊥ ∧ Nat.card (support (weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha))=3 ∧ Nat.card (Orbit L (scalarFrobenius F L) (commonLevel 3) 3 alpha)=3 ∧
          ∀(z:Lˣ)(hgraph:∀x:Lˣ,weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha (z*x⁻¹)=weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha x),
          ∃c:Lˣ,c∈support (weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha) ∧ c⁻¹*(z*c⁻¹)∉stabilizer (weight L (scalarFrobenius F L) (commonLevel 3) 3 alpha) ∧
            ∃y:Orbit L (scalarFrobenius F L) (commonLevel 3) 3 alpha,graph L (scalarFrobenius F L) (commonLevel 3) 3 alpha z hgraph y≠y ∧ graph L (scalarFrobenius F L) (commonLevel 3) 3 alpha z hgraph (graph L (scalarFrobenius F L) (commonLevel 3) 3 alpha z hgraph y)=y ∧
              GeneralLinearWeightCentralizerR6.centralizer (Index L (scalarFrobenius F L) (commonLevel 3) 3 alpha)
                (ScalarLabelGraphCocharacterR6.sourceWeights L (scalarFrobenius F L) (commonLevel 3) 3 alpha z c) L≠⊤))) := by
  obtain ⟨alpha,ha,hcase⟩ := SourceLinearConstituentParametrizationR6.exists_source_shape_cases
    F L p psi h hb hJordan hGL hEx U hE2 3 (by omega) chi
  refine ⟨alpha,ha,?_⟩
  rcases hcase with hstairs | hnon
  · refine Or.inr ⟨hstairs,ActualScalarRankThreeLabelsR6.point_profiles
      L (scalarFrobenius F L) (commonLevel 3) alpha hstairs,fun hnot => ?_⟩
    have hc := ActualScalarRankThreeResidualR6.support_and_quotient_card
      L (scalarFrobenius F L) (commonLevel 3) alpha hstairs hnot
    exact ⟨ActualScalarRankThreeResidualR6.stabilizer_trivial
      L (scalarFrobenius F L) (commonLevel 3) alpha hstairs hnot,hc.1,hc.2,
      fun z hgraph => ActualScalarRankThreeResidualR6.graph_exchanges_pair
        L (scalarFrobenius F L) (commonLevel 3) alpha hstairs hnot z hgraph⟩
  · exact Or.inl hnon

end Feit.SourceLinearRankThreeResidualR6
