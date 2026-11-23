import Feit.SourceUnitaryConstituentParametrizationR6
import Feit.ActualScalarStaircaseResidualR6

/-! Every actual original SU irreducible has a fixed-published source label,
and its residual cases are DERIVED from that label. All local shapes are
either staircase or one is nonstaircase. For every actual corrected graph
action, derive uniform, a genuine exchanged scalar-orbit pair with a proper
original weight centralizer, or unequal. No desired family form or orbit
case is assumed. The absence-of-graph and rational proper-Levi source joins
remain separate. Source: typea_assembly.tex12--63. -/

noncomputable section
open scoped Classical
namespace Feit.SourceUnitaryStaircaseResidualR6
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
  (n : ℕ) (hn : 0<n)

local instance torusFintype : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
    (inverseFrobenius F L) (commonLevel n)) := Fintype.ofFinite _

local instance finiteGU : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance finiteSU : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hGU hEx hE2

theorem exists_source_residuals (chi : Irr (standardSU F K hquad n)) :
    ∃ alpha : UnitaryScalarLabels F L n,
      Irr.LiesAbove (toGU F K hquad n) chi (U.character n hn alpha) ∧
      ((∃o,∀a,alpha.val o≠staircase a) ∨
       ((∀o,∃a,alpha.val o=staircase a) ∧
        ∀ (z : Lˣ) (hgraph : ∀x : Lˣ,
          weight L (inverseFrobenius F L) (commonLevel n) n alpha (z*x⁻¹)=
            weight L (inverseFrobenius F L) (commonLevel n) n alpha x),
        ((∃ c : Lˣ, c∈support (weight L (inverseFrobenius F L) (commonLevel n) n alpha) ∧
      (∀x∈support (weight L (inverseFrobenius F L) (commonLevel n) n alpha),c⁻¹*x∈stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha)) ∧
      (Nat.card (stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha))=1 ∨
        2≤Nat.card (stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha))) ∧
      ∃ a : ℕ, 0<a ∧
        pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha=(fun x => if x∈OrdinaryUniformRootCosetR6.coset
          (Nat.card (stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha))) c then staircase a else ⊥) ∧
        OrdinaryUniformRootCosetR6.Stable (inverseFrobenius F L) (Nat.card (stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha))) c ∧
        n=Nat.card (stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha))*(a*(a+1)/2)) ∨
    (∃ c : Lˣ, c∈support (weight L (inverseFrobenius F L) (commonLevel n) n alpha) ∧
      c⁻¹*(z*c⁻¹)∉stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha) ∧
      ∃ y : Orbit L (inverseFrobenius F L) (commonLevel n) n alpha,
        graph L (inverseFrobenius F L) (commonLevel n) n alpha z hgraph y≠y ∧
        graph L (inverseFrobenius F L) (commonLevel n) n alpha z hgraph (graph L (inverseFrobenius F L) (commonLevel n) n alpha z hgraph y)=y ∧
        GeneralLinearWeightCentralizerR6.centralizer (Index L (inverseFrobenius F L) (commonLevel n) n alpha)
          (ScalarLabelGraphCocharacterR6.sourceWeights L (inverseFrobenius F L) (commonLevel n) n alpha z c) L≠⊤) ∨
    (∃ c e : Lˣ, c∈support (weight L (inverseFrobenius F L) (commonLevel n) n alpha) ∧
      e∈support (weight L (inverseFrobenius F L) (commonLevel n) n alpha) ∧ c⁻¹*e∉stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha) ∧
      (∀x∈support (weight L (inverseFrobenius F L) (commonLevel n) n alpha),graphFixed (stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha)) z x) ∧
      ∃ c0 : Lˣ, ∃ a b : ℕ, 0<b ∧ b<a ∧
        pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha=FiniteSourceTwoColourTorusR6.scalarColour
          (Nat.card (stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha))) c0 a b ∧
        OrdinaryUniformRootCosetR6.Stable (inverseFrobenius F L) (Nat.card (stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha))) c0 ∧
        n=Nat.card (stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha))*(a*(a+1)/2+b*(b+1)/2))))) := by
  obtain ⟨alpha,ha,hcase⟩ := SourceUnitaryConstituentParametrizationR6.exists_source_shape_cases
    F K L hquad e hGrove p psi h hb hJordan hGU hEx U hE2 n hn chi
  refine ⟨alpha,ha,?_⟩
  rcases hcase with hstairs | hnon
  · exact Or.inr ⟨hstairs,fun z hgraph =>
      ActualScalarStaircaseResidualR6.residual_alternatives
        L (inverseFrobenius F L) (commonLevel n) n alpha hn hstairs z hgraph⟩
  · exact Or.inl hnon

end Feit.SourceUnitaryStaircaseResidualR6
