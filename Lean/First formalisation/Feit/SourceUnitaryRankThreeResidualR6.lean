import Feit.SourceUnitaryConstituentParametrizationR6
import Feit.ActualScalarRankThreeResidualR6

/-! Every original rank-three constituent has a fixed-published source label.
The staircase alternatives are derived from its actual total size. In the
non-one-orbit case the full scalar stabilizer is trivial, the actual quotient
has three points, and every genuine corrected graph action exchanges a pair.
No quasi-isolation, pure-graph existence or rational Levi inference is made.
Source: typea_assembly.tex 65--85. -/

noncomputable section
open scoped Classical
namespace Feit.SourceUnitaryRankThreeResidualR6
open NormalizedUnitarySourceCharacterInterfaceR6 ActualSourceScalarLabelsR5
open FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6 WeightedScalarStabilizerR6
open ScalarGraphFixedCosetsR6 StaircaseYoungDiagramsR2
open ScalarLabelProjectiveCentralizerR6 ScalarLabelGraphOrbitQuotientR6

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

local instance torusFintype : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
    (inverseFrobenius F L) (commonLevel 3)) := Fintype.ofFinite _

local instance finiteGU : Finite (standardGU F K hquad 3) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance finiteSU : Finite (standardSU F K hquad 3) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hGU hEx hE2

theorem exists_source_rank_three (chi : Irr (standardSU F K hquad 3)) :
    ∃alpha : UnitaryScalarLabels F L 3,
      Irr.LiesAbove (toGU F K hquad 3) chi (U.character 3 (by omega) alpha) ∧
      ((∃o,∀a,alpha.val o≠staircase a) ∨
       ((∀o,∃a,alpha.val o=staircase a) ∧
        ((∃c:Lˣ,∀x,pointLabel L (inverseFrobenius F L) (commonLevel 3) 3 alpha x=if x=c then staircase 2 else ⊥) ∨
         (∃a b c:Lˣ,a≠b ∧ a≠c ∧ b≠c ∧ ∀x,
           pointLabel L (inverseFrobenius F L) (commonLevel 3) 3 alpha x=if x=a ∨ x=b ∨ x=c then staircase 1 else ⊥)) ∧
        ((¬∃c,c∈support (weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha) ∧ ∀x∈support (weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha),c⁻¹*x∈stabilizer (weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha)) →
          stabilizer (weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha)=⊥ ∧ Nat.card (support (weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha))=3 ∧ Nat.card (Orbit L (inverseFrobenius F L) (commonLevel 3) 3 alpha)=3 ∧
          ∀(z:Lˣ)(hgraph:∀x:Lˣ,weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha (z*x⁻¹)=weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha x),
          ∃c:Lˣ,c∈support (weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha) ∧ c⁻¹*(z*c⁻¹)∉stabilizer (weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha) ∧
            ∃y:Orbit L (inverseFrobenius F L) (commonLevel 3) 3 alpha,graph L (inverseFrobenius F L) (commonLevel 3) 3 alpha z hgraph y≠y ∧ graph L (inverseFrobenius F L) (commonLevel 3) 3 alpha z hgraph (graph L (inverseFrobenius F L) (commonLevel 3) 3 alpha z hgraph y)=y ∧
              GeneralLinearWeightCentralizerR6.centralizer (Index L (inverseFrobenius F L) (commonLevel 3) 3 alpha)
                (ScalarLabelGraphCocharacterR6.sourceWeights L (inverseFrobenius F L) (commonLevel 3) 3 alpha z c) L≠⊤))) := by
  obtain ⟨alpha,ha,hcase⟩ := SourceUnitaryConstituentParametrizationR6.exists_source_shape_cases
    F K L hquad e hGrove p psi h hb hJordan hGU hEx U hE2 3 (by omega) chi
  refine ⟨alpha,ha,?_⟩
  rcases hcase with hstairs | hnon
  · refine Or.inr ⟨hstairs,ActualScalarRankThreeLabelsR6.point_profiles
      L (inverseFrobenius F L) (commonLevel 3) alpha hstairs,fun hnot => ?_⟩
    have hc := ActualScalarRankThreeResidualR6.support_and_quotient_card
      L (inverseFrobenius F L) (commonLevel 3) alpha hstairs hnot
    exact ⟨ActualScalarRankThreeResidualR6.stabilizer_trivial
      L (inverseFrobenius F L) (commonLevel 3) alpha hstairs hnot,hc.1,hc.2,
      fun z hgraph => ActualScalarRankThreeResidualR6.graph_exchanges_pair
        L (inverseFrobenius F L) (commonLevel 3) alpha hstairs hnot z hgraph⟩
  · exact Or.inl hnon

end Feit.SourceUnitaryRankThreeResidualR6
