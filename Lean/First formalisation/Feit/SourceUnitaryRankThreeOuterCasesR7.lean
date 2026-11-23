import Feit.SourceUnitaryOuterCaseAlternativesR7
import Feit.ActualScalarRankThreeResidualR6
import Feit.StandardUnitaryGraphNonInnerR7

/-! Actual rank-three original GU/SU staircase residual alternatives with
the SAME e and psi. The full scalar stabilizer is trivial, the original orbit
quotient has three points, and the standard graph class is nonidentity. The
actual unequal family is impossible. Thus either E omits this graph class,
or a compensated graph exchanges an orbit pair; both alternatives give proper
SAME-source rational GU/SU subgroups with full projective centralizer containment.
No geometric Levi or character induction is inferred. The original perfect/
simple hypotheses, and hence their genuine small-group exclusions, are retained.
Source: typea_assembly.tex65--89. -/

noncomputable section
open scoped Classical
namespace Feit.SourceUnitaryRankThreeOuterCasesR7
open FiniteTorusCharacterFourierR3 ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3
open FiniteUnitaryEigenKernelProfilesR3 NormalizedUnitarySourceCharacterInterfaceR6
open ScalarLabelPointExtensionR6 CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardSpecialUnitaryAutomorphismsR3 SourceUnitaryActionOuterR7
open ScalarLabelWeightedSupportR6 WeightedScalarStabilizerR6 StaircaseYoungDiagramsR2
open StandardUnitaryStabilizerImageR7 FiniteClassicalLangStatementR6

local instance specialFinite (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (hn : 0<3) (alpha : UnitaryScalarLabels F L 3)
  (rho : Irr (standardGU F K hquad 3)) (hrho : rho=U.character 3 hn alpha)
  (chi : Irr (standardSU F K hquad 3)) (hchi : Irr.LiesAbove (toGU F K hquad 3) chi rho)


variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad 3)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad 3)]




include hE2 hrho hchi hsep hGU hKL in
theorem alternatives (hLang : UnitaryStatement F L)
    (hstairs : ∀o,∃a,alpha.val o=staircase a)
    (hnot : ¬∃c : Lˣ,c∈support (weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha) ∧
      ∀x∈support (weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha),
        c⁻¹*x∈stabilizer (weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha)) :
    projection F K hquad 3 (graph F K hquad 3)≠1 ∧
    stabilizer (weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha)=⊥ ∧
    Nat.card (ScalarLabelGraphOrbitQuotientR6.Orbit L (inverseFrobenius F L) (commonLevel 3) 3 alpha)=3 ∧
    (
    (projection F K hquad 3 (graph F K hquad 3)∉image F K hquad 3 chi ∧
      SourceUnitaryRationalOrbitSubgroupR6.subgroupL F L (commonLevel 3) 3 alpha hn hLang K hquad e < ⊤ ∧
      SourceUnitaryRationalOrbitSubgroupR6.subgroupM F L (commonLevel 3) 3 alpha hn hLang K hquad e < ⊤ ∧
      (FullProjectiveCentralizerR6.fullCentralizer K (Fin 3)
        (SourceUnitaryLangDescentR6.sourcePoint F L (commonLevel 3) 3 alpha hn hLang K hquad e).val).comap
          (standardGU F K hquad 3).subtype ≤
            SourceUnitaryRationalOrbitSubgroupR6.subgroupL F L (commonLevel 3) 3 alpha hn hLang K hquad e) ∨
    (∃g : standardGU F K hquad 3,
      Irr.automorphism (conjugation F K hquad 3 g*graph F K hquad 3) chi=chi ∧
      ∃z : fixedTorus (inverseFrobenius F L) 1,
        (∀x,pointLabel L (inverseFrobenius F L) (commonLevel 3) 3 alpha (z.val*x⁻¹)=
          pointLabel L (inverseFrobenius F L) (commonLevel 3) 3 alpha x) ∧
        ∃hgraph : ∀x,weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha (z.val*x⁻¹)=
          weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha x,
        ∃a : Lˣ,a∈support (weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha) ∧
          a⁻¹*(z.val*a⁻¹)∉stabilizer (weight L (inverseFrobenius F L) (commonLevel 3) 3 alpha) ∧
          SourceUnitaryRationalGraphSubgroupR6.subgroupL F L (commonLevel 3) 3 alpha hn hLang K hquad e z hgraph < ⊤ ∧
          SourceUnitaryRationalGraphSubgroupR6.subgroupM F L (commonLevel 3) 3 alpha hn hLang K hquad e z hgraph < ⊤ ∧
          (FullProjectiveCentralizerR6.fullCentralizer K (Fin 3)
            (SourceUnitaryLangDescentR6.sourcePoint F L (commonLevel 3) 3 alpha hn hLang K hquad e).val).comap
              (standardGU F K hquad 3).subtype ≤
                SourceUnitaryRationalGraphSubgroupR6.subgroupL F L (commonLevel 3) 3 alpha hn hLang K hquad e z hgraph)) := by
  refine ⟨StandardUnitaryGraphNonInnerR7.projection_graph_ne_one F K hquad 3 hKL (by omega),
    ActualScalarRankThreeResidualR6.stabilizer_trivial L (inverseFrobenius F L) (commonLevel 3) alpha hstairs hnot,
    (ActualScalarRankThreeResidualR6.support_and_quotient_card L (inverseFrobenius F L) (commonLevel 3) alpha hstairs hnot).2,?_⟩
  rcases SourceUnitaryOuterCaseAlternativesR7.alternatives h hb hJordan hGU hsep F K L hquad e hGrove
    p psi U hE2 3 hn alpha rho hrho chi hchi hKL (by omega) hLang hstairs hnot with hno | hmove | hunequal
  · exact Or.inl hno
  · exact Or.inr hmove
  · obtain ⟨c0,a,b,hb,hba,hprofile,hstable,hrank⟩ := hunequal
    exact (ActualScalarRankThreeLabelsR6.unequal_impossible L (inverseFrobenius F L)
      (commonLevel 3) alpha a b hb hba hrank).elim

end Feit.SourceUnitaryRankThreeOuterCasesR7
