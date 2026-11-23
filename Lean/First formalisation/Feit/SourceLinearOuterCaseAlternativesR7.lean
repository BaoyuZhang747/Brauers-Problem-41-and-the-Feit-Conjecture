import Feit.SourceLinearWholeStabilizerR7
import Feit.ActualScalarStaircaseResidualR6
import Feit.SourceLinearRationalGraphSubgroupR6
import Feit.SourceLinearRationalProperR6

/-! Actual published-source staircase alternatives governed by the WHOLE
original constituent-stabilizer image. Outside the single full-scalar orbit,
derive no standard graph class with proper rational orbit subgroups, or an
actual compensated graph and proper all-pair rational subgroups, or the literal
unequal family with its original rank and Frobenius stability. Both subgroup
branches contain the full projective centralizer of the SAME descended source.
No quasi-isolation/Levi recognition or character induction is inferred here.
Source: typea_proper_levi.tex and typea_assembly.tex22--63. -/

noncomputable section
open scoped Classical
namespace Feit.SourceLinearOuterCaseAlternativesR7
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
  (n : ℕ) (hn : 0<n) (alpha : LinearScalarLabels F L n)
  (rho : Irr (Matrix (Fin n) (Fin n) F)ˣ) (hrho : rho=U.character n hn alpha)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n)


include hE2 hrho hchi hsep hGL hKL hn3 in
theorem alternatives (hLang : LinearStatement F L)
    (hstairs : ∀o,∃a,alpha.val o=staircase a)
    (hnot : ¬∃c : Lˣ,c∈support (weight L (scalarFrobenius F L) (commonLevel n) n alpha) ∧
      ∀x∈support (weight L (scalarFrobenius F L) (commonLevel n) n alpha),
        c⁻¹*x∈stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha)) :
    (projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n))∉image F (Fin n) chi ∧
      rationalGL F L (commonLevel n) n alpha hn hLang < ⊤ ∧
      rationalSL F L (commonLevel n) n alpha hn hLang < ⊤ ∧
      FullProjectiveCentralizerR6.fullCentralizer F (Fin n)
        (SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang) ≤
          rationalGL F L (commonLevel n) n alpha hn hLang) ∨
    (∃g : GeneralLinearGroup (Fin n) F,
      Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*StandardLinearAutomorphismsR3.graph F (Fin n)) chi=chi ∧
      ∃z : fixedTorus (scalarFrobenius F L) 1,
        (∀x,pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=
          pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha x) ∧
        ∃hgraph : ∀x,weight L (scalarFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=
          weight L (scalarFrobenius F L) (commonLevel n) n alpha x,
        ∃a : Lˣ,a∈support (weight L (scalarFrobenius F L) (commonLevel n) n alpha) ∧
          a⁻¹*(z.val*a⁻¹)∉stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha) ∧
          SourceLinearRationalGraphSubgroupR6.subgroupL F L (commonLevel n) n alpha hn hLang z.val hgraph < ⊤ ∧
          SourceLinearRationalGraphSubgroupR6.subgroupM F L (commonLevel n) n alpha hn hLang z.val hgraph < ⊤ ∧
          FullProjectiveCentralizerR6.fullCentralizer F (Fin n)
            (SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang) ≤
              SourceLinearRationalGraphSubgroupR6.subgroupL F L (commonLevel n) n alpha hn hLang z.val hgraph) ∨
    (∃c0 : Lˣ,∃a b : ℕ,0<b ∧ b<a ∧
      pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha=
        FiniteSourceTwoColourTorusR6.scalarColour
          (Nat.card (stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha))) c0 a b ∧
      OrdinaryUniformRootCosetR6.Stable (scalarFrobenius F L)
        (Nat.card (stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha))) c0 ∧
      n=Nat.card (stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha))*(a*(a+1)/2+b*(b+1)/2)) := by
  by_cases hE : projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n))∈image F (Fin n) chi
  · obtain ⟨g,hg,z,hz⟩ := SourceLinearWholeStabilizerR7.pure_graph_points
      h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hKL hn3 hE
    have hw : ∀x,weight L (scalarFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=
        weight L (scalarFrobenius F L) (commonLevel n) n alpha x :=
      fun x => congrArg YoungDiagram.card (hz x)
    rcases ActualScalarStaircaseResidualR6.residual_alternatives L (scalarFrobenius F L)
      (commonLevel n) n alpha hn hstairs z.val hw with hu | hm | he
    · obtain ⟨c,hc,horbit,_⟩ := hu
      exact (hnot ⟨c,hc,horbit⟩).elim
    · obtain ⟨a,ha,hna,_⟩ := hm
      exact Or.inr (Or.inl ⟨g,hg,z,hz,hw,a,ha,hna,
        SourceLinearRationalGraphSubgroupR6.subgroupL_proper F L (commonLevel n) n alpha hn hLang z.val hw a ha hna,
        SourceLinearRationalGraphSubgroupR6.subgroupM_proper F L (commonLevel n) n alpha hn hLang z.val hw a ha hna,
        SourceLinearRationalGraphSubgroupR6.fullProjective_le F L (commonLevel n) n alpha hn hLang z.val hw⟩)
    · obtain ⟨c,e,hc,he,hce,hfixed,hfamily⟩ := he
      exact Or.inr (Or.inr hfamily)
  · obtain ⟨c,hc⟩ := support_nonempty L (scalarFrobenius F L) (commonLevel n) n alpha hn
    have hnall : ¬∀x∈support (weight L (scalarFrobenius F L) (commonLevel n) n alpha),
        c⁻¹*x∈stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha) :=
      fun hall => hnot ⟨c,hc,hall⟩
    obtain ⟨e,he⟩ := not_forall.mp hnall
    obtain ⟨he,hce⟩ := Classical.not_imp.mp he
    obtain ⟨hL,hM⟩ := SourceLinearRationalProperR6.proper_of_original_orbits
      F L (commonLevel n) n alpha hn hLang c e hc he hce
    exact Or.inl ⟨hE,hL,hM,
      SourceLinearRationalProjectiveR6.fullProjective_le F L (commonLevel n) n alpha hn hLang⟩

end Feit.SourceLinearOuterCaseAlternativesR7
