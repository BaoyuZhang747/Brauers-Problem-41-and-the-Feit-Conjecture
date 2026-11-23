import Feit.SourceLinearConstituentParametrizationR6
import Feit.ActualScalarStaircaseResidualR6

/-! Every actual original SL irreducible has a fixed-published source label,
and its residual cases are DERIVED from that label. All local shapes are
either staircase or one is nonstaircase. For every actual corrected graph
action, derive uniform, a genuine exchanged scalar-orbit pair with a proper
original weight centralizer, or unequal. No desired family form or orbit
case is assumed. The absence-of-graph and rational proper-Levi source joins
remain separate. Source: typea_assembly.tex12--63. -/

noncomputable section
open scoped Classical
namespace Feit.SourceLinearStaircaseResidualR6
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
  (n : ℕ) (hn : 0<n)

local instance torusFintype : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
    (scalarFrobenius F L) (commonLevel n)) := Fintype.ofFinite _

include hGL hEx hE2

theorem exists_source_residuals (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)) :
    ∃ alpha : LinearScalarLabels F L n,
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi (U.character n hn alpha) ∧
      ((∃o,∀a,alpha.val o≠staircase a) ∨
       ((∀o,∃a,alpha.val o=staircase a) ∧
        ∀ (z : Lˣ) (hgraph : ∀x : Lˣ,
          weight L (scalarFrobenius F L) (commonLevel n) n alpha (z*x⁻¹)=
            weight L (scalarFrobenius F L) (commonLevel n) n alpha x),
        ((∃ c : Lˣ, c∈support (weight L (scalarFrobenius F L) (commonLevel n) n alpha) ∧
      (∀x∈support (weight L (scalarFrobenius F L) (commonLevel n) n alpha),c⁻¹*x∈stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha)) ∧
      (Nat.card (stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha))=1 ∨
        2≤Nat.card (stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha))) ∧
      ∃ a : ℕ, 0<a ∧
        pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha=(fun x => if x∈OrdinaryUniformRootCosetR6.coset
          (Nat.card (stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha))) c then staircase a else ⊥) ∧
        OrdinaryUniformRootCosetR6.Stable (scalarFrobenius F L) (Nat.card (stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha))) c ∧
        n=Nat.card (stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha))*(a*(a+1)/2)) ∨
    (∃ c : Lˣ, c∈support (weight L (scalarFrobenius F L) (commonLevel n) n alpha) ∧
      c⁻¹*(z*c⁻¹)∉stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha) ∧
      ∃ y : Orbit L (scalarFrobenius F L) (commonLevel n) n alpha,
        graph L (scalarFrobenius F L) (commonLevel n) n alpha z hgraph y≠y ∧
        graph L (scalarFrobenius F L) (commonLevel n) n alpha z hgraph (graph L (scalarFrobenius F L) (commonLevel n) n alpha z hgraph y)=y ∧
        GeneralLinearWeightCentralizerR6.centralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha)
          (ScalarLabelGraphCocharacterR6.sourceWeights L (scalarFrobenius F L) (commonLevel n) n alpha z c) L≠⊤) ∨
    (∃ c e : Lˣ, c∈support (weight L (scalarFrobenius F L) (commonLevel n) n alpha) ∧
      e∈support (weight L (scalarFrobenius F L) (commonLevel n) n alpha) ∧ c⁻¹*e∉stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha) ∧
      (∀x∈support (weight L (scalarFrobenius F L) (commonLevel n) n alpha),graphFixed (stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha)) z x) ∧
      ∃ c0 : Lˣ, ∃ a b : ℕ, 0<b ∧ b<a ∧
        pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha=FiniteSourceTwoColourTorusR6.scalarColour
          (Nat.card (stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha))) c0 a b ∧
        OrdinaryUniformRootCosetR6.Stable (scalarFrobenius F L) (Nat.card (stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha))) c0 ∧
        n=Nat.card (stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha))*(a*(a+1)/2+b*(b+1)/2))))) := by
  obtain ⟨alpha,ha,hcase⟩ := SourceLinearConstituentParametrizationR6.exists_source_shape_cases
    F L p psi h hb hJordan hGL hEx U hE2 n hn chi
  refine ⟨alpha,ha,?_⟩
  rcases hcase with hstairs | hnon
  · exact Or.inr ⟨hstairs,fun z hgraph =>
      ActualScalarStaircaseResidualR6.residual_alternatives
        L (scalarFrobenius F L) (commonLevel n) n alpha hn hstairs z hgraph⟩
  · exact Or.inl hnon

end Feit.SourceLinearStaircaseResidualR6
