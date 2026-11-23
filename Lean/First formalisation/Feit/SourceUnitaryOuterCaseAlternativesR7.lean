import Feit.SourceUnitaryWholeStabilizerR7
import Feit.ActualScalarStaircaseResidualR6
import Feit.SourceUnitaryRationalOrbitSubgroupR6

/-! Actual original GU/SU residual cases using the WHOLE constituent-stabilizer
image and the SAME e, psi and descended source. The non-single-full-scalar-orbit
staircase branch yields no standard graph class with proper orbit subgroups,
or an actual compensated graph with proper all-pair subgroups, or the literal
unequal family with original Frobenius stability/rank. Both subgroup branches
contain the SAME full projective centralizer. No graph-class nonidentity,
geometric Levi recognition, quasi-isolation implication or induction is asserted.
Source: typea_proper_levi.tex and typea_assembly.tex22--63. -/

noncomputable section
open scoped Classical
namespace Feit.SourceUnitaryOuterCaseAlternativesR7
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
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
  (chi : Irr (standardSU F K hquad n)) (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)


variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3≤n)


include hE2 hrho hchi hsep hGU hKL hn3 in
theorem alternatives (hLang : UnitaryStatement F L)
    (hstairs : ∀o,∃a,alpha.val o=staircase a)
    (hnot : ¬∃c : Lˣ,c∈support (weight L (inverseFrobenius F L) (commonLevel n) n alpha) ∧
      ∀x∈support (weight L (inverseFrobenius F L) (commonLevel n) n alpha),
        c⁻¹*x∈stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha)) :
    (projection F K hquad n (graph F K hquad n)∉image F K hquad n chi ∧
      SourceUnitaryRationalOrbitSubgroupR6.subgroupL F L (commonLevel n) n alpha hn hLang K hquad e < ⊤ ∧
      SourceUnitaryRationalOrbitSubgroupR6.subgroupM F L (commonLevel n) n alpha hn hLang K hquad e < ⊤ ∧
      (FullProjectiveCentralizerR6.fullCentralizer K (Fin n)
        (SourceUnitaryLangDescentR6.sourcePoint F L (commonLevel n) n alpha hn hLang K hquad e).val).comap
          (standardGU F K hquad n).subtype ≤
            SourceUnitaryRationalOrbitSubgroupR6.subgroupL F L (commonLevel n) n alpha hn hLang K hquad e) ∨
    (∃g : standardGU F K hquad n,
      Irr.automorphism (conjugation F K hquad n g*graph F K hquad n) chi=chi ∧
      ∃z : fixedTorus (inverseFrobenius F L) 1,
        (∀x,pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=
          pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha x) ∧
        ∃hgraph : ∀x,weight L (inverseFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=
          weight L (inverseFrobenius F L) (commonLevel n) n alpha x,
        ∃a : Lˣ,a∈support (weight L (inverseFrobenius F L) (commonLevel n) n alpha) ∧
          a⁻¹*(z.val*a⁻¹)∉stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha) ∧
          SourceUnitaryRationalGraphSubgroupR6.subgroupL F L (commonLevel n) n alpha hn hLang K hquad e z hgraph < ⊤ ∧
          SourceUnitaryRationalGraphSubgroupR6.subgroupM F L (commonLevel n) n alpha hn hLang K hquad e z hgraph < ⊤ ∧
          (FullProjectiveCentralizerR6.fullCentralizer K (Fin n)
            (SourceUnitaryLangDescentR6.sourcePoint F L (commonLevel n) n alpha hn hLang K hquad e).val).comap
              (standardGU F K hquad n).subtype ≤
                SourceUnitaryRationalGraphSubgroupR6.subgroupL F L (commonLevel n) n alpha hn hLang K hquad e z hgraph) ∨
    (∃c0 : Lˣ,∃a b : ℕ,0<b ∧ b<a ∧
      pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha=
        FiniteSourceTwoColourTorusR6.scalarColour
          (Nat.card (stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha))) c0 a b ∧
      OrdinaryUniformRootCosetR6.Stable (inverseFrobenius F L)
        (Nat.card (stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha))) c0 ∧
      n=Nat.card (stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha))*(a*(a+1)/2+b*(b+1)/2)) := by
  by_cases hE : projection F K hquad n (graph F K hquad n)∈image F K hquad n chi
  · obtain ⟨g,hg,z,hz⟩ := SourceUnitaryWholeStabilizerR7.pure_graph_points
      h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi hKL hn3 hE
    have hw : ∀x,weight L (inverseFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=
        weight L (inverseFrobenius F L) (commonLevel n) n alpha x :=
      fun x => congrArg YoungDiagram.card (hz x)
    rcases ActualScalarStaircaseResidualR6.residual_alternatives L (inverseFrobenius F L)
      (commonLevel n) n alpha hn hstairs z.val hw with hu | hm | he
    · obtain ⟨c,hc,horbit,_⟩ := hu
      exact (hnot ⟨c,hc,horbit⟩).elim
    · obtain ⟨a,ha,hna,_⟩ := hm
      exact Or.inr (Or.inl ⟨g,hg,z,hz,hw,a,ha,hna,
        SourceUnitaryRationalProperR6.subgroupL_proper F L (commonLevel n) n alpha hn hLang K hquad e z hw hn3 a ha hna,
        SourceUnitaryRationalProperR6.subgroupM_proper F L (commonLevel n) n alpha hn hLang K hquad e z hw hn3 a ha hna,
        SourceUnitaryRationalProjectiveR6.fullCentralizer_le F L (commonLevel n) n alpha hn hLang K hquad e z hw⟩)
    · obtain ⟨c,y,hc,hy,hcy,hfixed,hfamily⟩ := he
      exact Or.inr (Or.inr hfamily)
  · obtain ⟨c,hc⟩ := support_nonempty L (inverseFrobenius F L) (commonLevel n) n alpha hn
    have hnall : ¬∀x∈support (weight L (inverseFrobenius F L) (commonLevel n) n alpha),
        c⁻¹*x∈stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha) :=
      fun hall => hnot ⟨c,hc,hall⟩
    obtain ⟨y,hy⟩ := not_forall.mp hnall
    obtain ⟨hy,hcy⟩ := Classical.not_imp.mp hy
    obtain ⟨hL,hM⟩ := SourceUnitaryRationalOrbitSubgroupR6.proper_of_original_orbits
      F L (commonLevel n) n alpha hn hLang K hquad e hn3 c y hc hy hcy
    exact Or.inl ⟨hE,hL,hM,
      SourceUnitaryRationalOrbitSubgroupR6.fullCentralizer_le F L (commonLevel n) n alpha hn hLang K hquad e⟩

end Feit.SourceUnitaryOuterCaseAlternativesR7
