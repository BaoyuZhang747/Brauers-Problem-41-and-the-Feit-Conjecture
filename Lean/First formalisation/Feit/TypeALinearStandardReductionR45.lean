import Feit.SourceOriginalTypeACaseConclusionsR8
import Feit.TypeAChosenGraphAlternativesR45

/-! Actual standard Type-A reduction with one original constituent.
The retained native singleton/uniform/nonstaircase/unequal constructions give
the matched pair. Only the two proper-Levi alternatives remain, with the graph
scalar definitionally identical to that used by the new mixed caller.
No branch matched conclusion or classification is an input. This reduction
does not yet supply the raw geometric source dictionaries for those two cases. -/
noncomputable section
open scoped Classical
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxErrors 10

namespace Feit.TypeALinearStandardReductionR45
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearConcretePrimalR7 SourceLinearRationalSpecialActionsR6
open SourceLinearRationalWeightSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open VirtualFiberProduct

open NormalizedLinearSourceCharacterInterfaceR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open ActualSourceScalarLabelsR5 FiniteMatrixPrimaryOrbitsR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open SourcePacketTwoColourR6 OrdinaryUnequalSelectorCoordinatesR6
open SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open OrdinaryUniformSelectorGeometryR6 SourceLinearMatchedCasesR6


open NormalizedLinearSourceCharacterInterfaceR6
open SourcePacketCriterionR6 ActualSourceScalarLabelsR5 FiniteMatrixPrimaryOrbitsR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6 WeightedScalarStabilizerR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformActualLabelsR6 SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open ActualScalarFamilyCharactersR6 CenteredUnipotentCharacterValuesR2

open NormalizedLinearSourceCharacterInterfaceR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open ActualSourceScalarLabelsR5 FiniteMatrixPrimaryOrbitsR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformActualLabelsR6 OrdinaryUniformSelectorCoordinatesR6
open SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open OrdinaryUniformSelectorGeometryR6 SourceLinearMatchedCasesR6

open MarkedLinearNonstaircaseConclusionR6 MarkedLinearSourceLeviR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearInflationPacketsR6 MarkedLinearSourceCoordinatesR6
open SelectorStabilizerGeometryR2 GreenAllRankCharactersR6
open NormalizedLinearSourceCharacterInterfaceR6

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGLunip : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hKostka : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (hEx : FullGreenFormulaClassificationInputR5.LinearCharacterExhaustionInput h hb hJordan hGL)
  (hres : GreenUnipotentRestrictionInputR3.LinearUnipotentRestrictionInput h hb hJordan)
  (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (n : ℕ)
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n)) := Fintype.ofFinite _
variable (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (hCycles : ∀r:ℕ,∀hr:0<r,
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.LinearStatement (FiniteFrobeniusFixedFieldR6.field F L r) L)

  (psi : SourceFiniteFieldConventionR5.Convention L p) (V : PublishedSource F L p psi)
  (U : NormalizedLinearSourceCharacterInterfaceR6.LinearSourceMap F L p psi
    (NormalizedLinearSourceCharacterInterfaceR6.actualLinearTorusCoordinates F L))
  (hE2 : NormalizedLinearSourceCharacterInterfaceR6.LinearPublishedEvaluation F L p psi h hb hJordan
    (NormalizedLinearSourceCharacterInterfaceR6.actualLinearTorusCoordinates F L) U)
  (hEval : ClassicalToralDualityEvaluationInterfaceR7.ToralDualityEvaluationInput F L p psi V)
  (hColumn : ActualProfileToralColumnInterfaceR8.LinearColumnInput F L p psi V h hb hJordan)
  (hNat : ClassicalConcreteToralNaturalityR8.ToralColumnNaturalityInput F L p psi V)
  (hSigned : SignedSeriesBijectionInput p psi V)
  (hGalois : DLGaloisCommutationInput p psi V)
  (hCovariance : DLAutomorphismCommutationInput F L p psi V)
  (hPartition : RationalSeriesPartitionInput p psi V)
  (hConjugacy : RationalSeriesConjugacyInput F L p psi V)
  (hEquivariance : SeriesEquivarianceInput p psi V)
  (hNormalizer : OrdinarySeriesNormalizerInput p psi V)
  (hLift : PrimalRelativeNormalizerLiftInput (F:=F) (L:=L))
  (hAmbient : ClassicalAmbientDLEquivarianceInterfaceR8.AmbientSeriesEquivarianceInput p psi V)
variable [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
variable (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin n) F))
  (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)
  (input : ComplementConjugacyInputR3.PublishedInput)

variable (hHC : MacdonaldLinearHCStatementR6.ProductEvaluationStatement F L hJordan h hb)

include hLang ht hs hdual homega hmon hE2 hEval hColumn hNat hCycles hclosed hp hchar hSigned hGalois hCovariance
  hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hn3 hq
  hGL hGLunip hKostka hsep hEx hres hpieri hClassical input hHC in
/-- For the SAME original chi, four branches already give a full-stabilizer
matched pair; the remaining alternatives are exactly the two proper-Levi guards. -/
theorem original_standard_reduction
    (hBrauer : ∀ (G0 : Type) [Group G0] [Finite G0], BrauerRealisationInput G0) :
    letI : Group.IsPerfect (SpecialLinearGroup (Fin n) F) := (hClassical F n hn3).1
    letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n)) :=
      (hClassical F n hn3).2
    ∃ lam : ActualSourceScalarLabelsR5.LinearScalarLabels F L n,
    ∃ hAbove : Irr.LiesAbove SpecialLinearGroup.toGL chi (U.character n hn lam),
      Nonempty (CyclotomicMatchedPairRealization (SpecialLinearGroup (Fin n) F)
        chi.realization (automorphisms chi)) ∨
      ((∀ o, ∃ a, lam.val o = StaircaseYoungDiagramsR2.staircase a) ∧
       (¬ ∃ c : Lˣ, c ∈ support (weight L (scalarFrobenius F L) (commonLevel n) n lam) ∧
         ∀ x ∈ support (weight L (scalarFrobenius F L) (commonLevel n) n lam),
           c⁻¹ * x ∈ stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n lam)) ∧
       (StandardLinearStabilizerImageR7.projection F (Fin n)
           (StandardLinearAutomorphismsR3.graph F (Fin n)) ∉
             StandardLinearStabilizerImageR7.image F (Fin n) chi ∨
        ∃ hgraphE : StandardLinearStabilizerImageR7.projection F (Fin n)
            (StandardLinearAutomorphismsR3.graph F (Fin n)) ∈
              StandardLinearStabilizerImageR7.image F (Fin n) chi,
          let scalarData := TypeALinearOriginalGraphScalarR44.exists_from_original_outer
            h hb hJordan hGL hsep F L p psi U hE2 n hn lam
              (U.character n hn lam) rfl chi hAbove hKL hn3 f hq hgraphE
          ∃ u : Lˣ, weight L (scalarFrobenius F L) (commonLevel n) n lam u ≠ 0 ∧
            u⁻¹ * ((Classical.choose scalarData).val * u⁻¹) ∉
              stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n lam))) := by
  classical
  letI : Group.IsPerfect (SpecialLinearGroup (Fin n) F) := (hClassical F n hn3).1
  letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n)) :=
    (hClassical F n hn3).2
  set_option backward.isDefEq.respectTransparency true in
    have hparam := SourceOriginalSeriesParametrizationR8.linear_all_constituents
      h hb hJordan F L p psi U hE2 hGL hEx n hn V hEval hColumn hConjugacy hLang hCycles chi
  obtain ⟨lam, hAbove, _hseries⟩ := hparam
  refine ⟨lam, hAbove, ?_⟩
  by_cases hstairs : ∀ o, ∃ a, lam.val o = StaircaseYoungDiagramsR2.staircase a
  · by_cases horbit : ∃ c : Lˣ, c ∈ support (weight L (scalarFrobenius F L) (commonLevel n) n lam) ∧
        ∀ x ∈ support (weight L (scalarFrobenius F L) (commonLevel n) n lam),
          c⁻¹ * x ∈ stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n lam)
    · obtain ⟨c, hc, horbit⟩ := horbit
      by_cases hk1 : Nat.card (stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n lam)) = 1
      · obtain ⟨a, ha, hstable, hrank, hnative⟩ := SourceLinearPublishedSingletonConclusionR6.published_singleton_conclusion
          (h:=h) (hb:=hb) (hJordan:=hJordan) (hGL:=hGL) (hres:=hres) (ht:=ht) (F:=F) (L:=L) (p:=p) (psi:=psi) (U:=U) (hE2:=hE2) (n:=n) (hKL:=hKL) (hClassical:=hClassical) (hUnip:=hGLunip) (hm:=hKostka) (hn:=hn3) (lam:=lam) (rho:=(U.character n hn lam)) (hrho:=rfl) (hstairs:=hstairs) (c:=c) (hc:=hc) (horbit:=horbit) (hkcard:=hk1)
        obtain ⟨_, _, _, P, _⟩ := hnative (hBrauer _) (hBrauer _) chi hAbove
        exact Or.inl ⟨P⟩
      · have hkpos := ScalarLabelWeightedSupportR6.stabilizer_order_pos
          L (scalarFrobenius F L) (commonLevel n) n lam hn
        have hk2 : 2 ≤ Nat.card (stabilizer
            (weight L (scalarFrobenius F L) (commonLevel n) n lam)) := by omega
        obtain ⟨k, hkpos, hnative⟩ := SourceLinearPublishedUniformConclusionR6.published_uniform_conclusion
          (h:=h) (hb:=hb) (ht:=ht) (hs:=hs) (hdual:=hdual) (homega:=homega) (hmon:=hmon) (hJordan:=hJordan) (hGL:=hGL) (hGLunip:=hGLunip) (hKostka:=hKostka) (hsep:=hsep) (F:=F) (L:=L) (p:=p) (psi:=psi) (U:=U) (hE2:=hE2) (n:=n) (hKL:=hKL) (hClassical:=hClassical) (input:=input) (hn:=hn3) (lam:=lam) (rho:=(U.character n hn lam)) (hrho:=rfl) (hstairs:=hstairs) (c:=c) (hc:=hc) (horbit:=horbit) (hkcard:=hk2) (hSL:=hBrauer _)
        letI : NeZero k := ⟨hkpos.ne'⟩
        obtain ⟨horder, a, ha, hkp, hstable, hrank, t, ht0, htk, hphase, hnative⟩ := hnative
        obtain ⟨M0, eta0, hselect, _, _, _, _, _, P, _⟩ :=
          hnative (hBrauer _) (hBrauer _) chi hAbove
        exact Or.inl ⟨P⟩
    · have hnot := horbit
      by_cases hgraphE : StandardLinearStabilizerImageR7.projection F (Fin n)
          (StandardLinearAutomorphismsR3.graph F (Fin n)) ∈
            StandardLinearStabilizerImageR7.image F (Fin n) chi
      · have hcases := TypeAChosenGraphAlternativesR45.Linear.original_residual_alternatives
          h hb hJordan hGL hsep F L p psi U hE2 n hn lam
            (U.character n hn lam) rfl chi hAbove hKL hn3 f hq hgraphE hstairs hnot
        rcases hcases with hMoved | hUnequal
        · exact Or.inr ⟨hstairs, hnot, Or.inr ⟨hgraphE, hMoved⟩⟩
        · obtain ⟨c0, a0, b0, hb0, hba, hprofile, hstable, hrank⟩ := hUnequal
          obtain ⟨k, hkpos, hnative⟩ := SourcePublishedUnequalProfileConclusionsR8.Linear.unequal_profile_conclusion
              (h:=h) (hb:=hb) (ht:=ht) (hs:=hs) (hdual:=hdual) (homega:=homega) (hmon:=hmon) (hJordan:=hJordan) (hGL:=hGL) (hGLunip:=hGLunip) (hKostka:=hKostka) (hsep:=hsep) (F:=F) (L:=L) (p:=p) (psi:=psi) (U:=U) (hE2:=hE2) (n:=n) (lam:=lam) (rho:=(U.character n hn lam)) (hrho:=rfl) (c0:=c0) (a0:=a0) (b0:=b0) (hb0:=hb0) (hba:=hba) (hClassical:=hClassical) (input:=input) (hSL:=hBrauer _) (hn:=hn3) (hKL:=hKL) (hprofile:=hprofile) (hnot:=hnot)
          letI : NeZero k := ⟨hkpos.ne'⟩
          obtain ⟨horder, c, a, b, ha, hbpos, hab, h2kp, hstable', hrank', t,
            hodd, ht0, htk, hphase, hnative⟩ := hnative
          obtain ⟨M0, eta0, hselect, _, _, _, _, _, P, _⟩ :=
            hnative (hBrauer _) (hBrauer _) chi hAbove
          exact Or.inl ⟨P⟩
      · exact Or.inr ⟨hstairs, hnot, Or.inl hgraphE⟩
  · have hnonSource : ∃ o, ∀ a, lam.val o ≠ StaircaseYoungDiagramsR2.staircase a := by
      simpa only [not_forall, not_exists] using hstairs
    have hnative := SourceLinearNonstaircaseConclusionR6.source_nonstaircase_conclusion
          (h:=h) (hb:=hb) (ht:=ht) (hs:=hs) (homega:=homega) (hdual:=hdual) (hJordan:=hJordan) (hGL:=hGL) (hsep:=hsep) (F:=F) (L:=L) (p:=p) (psi:=psi) (U:=U) (hE2:=hE2) (n:=n) (chi:=chi) (hKL:=hKL) (hClassical:=hClassical) (hn:=hn3) (hpieri:=hpieri) (hHC:=hHC) (alpha:=lam) (hnonSource:=hnonSource) (originalRho:=(U.character n hn lam)) (hrho:=rfl) (hchiSource:=hAbove)
    obtain ⟨_, _, _, _, P, _⟩ := hnative
      (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _)
    exact Or.inl ⟨P⟩

end Feit.TypeALinearStandardReductionR45
