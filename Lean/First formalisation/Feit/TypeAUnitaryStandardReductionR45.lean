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

namespace Feit.TypeAUnitaryStandardReductionR45
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryConcretePrimalR7 SourceUnitaryRationalSpecialActionsR6
open SourceUnitaryRationalSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open VirtualFiberProduct
open CenteredStandardSpecialUnitaryR3
open NormalizedUnitarySourceCharacterInterfaceR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open ActualSourceScalarLabelsR5 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open SourcePacketTwoColourR6 OrdinaryUnequalSelectorCoordinatesR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open OrdinaryUniformSelectorGeometryR6 SourceUnitaryMatchedCasesR6


open NormalizedUnitarySourceCharacterInterfaceR6
open SourcePacketCriterionR6 ActualSourceScalarLabelsR5 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6 WeightedScalarStabilizerR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformActualLabelsR6 SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open ActualScalarFamilyCharactersR6 CenteredUnipotentCharacterValuesR2

open NormalizedUnitarySourceCharacterInterfaceR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open ActualSourceScalarLabelsR5 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformActualLabelsR6 OrdinaryUniformSelectorCoordinatesR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open OrdinaryUniformSelectorGeometryR6 SourceUnitaryMatchedCasesR6

open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open FiniteUnitaryEigenKernelProfilesR3 MarkedScalarLabelsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open MarkedUnitaryParabolicSupplementR6 MarkedUnitarySpecialNormalizerR6
open MarkedUnitaryDomainReturnsR6 MarkedUnitaryLeviCharactersR6
open MarkedUnitaryDeterminantR6 MarkedUnitaryLeviFactorsR6 MarkedUnitaryRetainedLiftR6
open MarkedUnitarySourceCoordinatesR6 MarkedUnitarySourceLeviR6
open SelectorStabilizerGeometryR2 GreenAllRankCharactersR6
open NormalizedUnitarySourceCharacterInterfaceR6

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hGUunip : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hKostka : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (hEx : FullGreenFormulaClassificationInputR5.UnitaryCharacterExhaustionInput h hb hJordan hGU)
  (hres : GreenUnipotentRestrictionInputR3.UnitaryUnipotentRestrictionInput h hb hJordan)
  (hpieri : FiniteSchurBranchingInputR6.OneBoxPieriInput)
  (hmn : FiniteSchurBranchingInputR6.TwoHookMurnaghanNakayamaInput)
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsepGL : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (n : ℕ)
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n)) := Fintype.ofFinite _
variable (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (hCycles : ∀r:ℕ,∀hr:0<r,
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.LinearStatement (FiniteFrobeniusFixedFieldR6.field F L r) L)
  (hOddCycles : ∀r:ℕ,∀hr:0<r,
    letI : Finite (FiniteFrobeniusFixedFieldR6.field F L r) := FiniteFrobeniusFixedFieldR6.finite F L r hr
    letI : Algebra.IsAlgebraic (FiniteFrobeniusFixedFieldR6.field F L r) L :=
      Algebra.IsAlgebraic.tower_top (K:=F) (FiniteFrobeniusFixedFieldR6.field F L r)
    FiniteClassicalLangStatementR6.UnitaryStatement (FiniteFrobeniusFixedFieldR6.field F L r) L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)
  (psi : SourceFiniteFieldConventionR5.Convention L p) (V : PublishedSource F L p psi)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (U : NormalizedUnitarySourceCharacterInterfaceR6.UnitarySourceMap F K L hquad iK p psi
    (NormalizedUnitarySourceCharacterInterfaceR6.actualUnitaryTorusCoordinates F K L hquad iK hGrove))
  (hE2 : NormalizedUnitarySourceCharacterInterfaceR6.UnitaryPublishedEvaluation F K L hquad iK p psi h hb hJordan
    (NormalizedUnitarySourceCharacterInterfaceR6.actualUnitaryTorusCoordinates F K L hquad iK hGrove) U)
  (hEval : ClassicalToralDualityEvaluationInterfaceR7.ToralDualityEvaluationInput F L p psi V)
  (hColumn : ActualProfileToralColumnInterfaceR8.UnitaryColumnInput F L p psi V h hb hJordan K hquad iK hGrove)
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
variable [Algebra (ZMod p) F] [Algebra (ZMod p) K]
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (standardSU F K hquad n))
local instance finiteSU (n : ℕ) : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance finiteGU (n : ℕ) : Finite (standardGU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance finiteLevi (a b : ℕ) : Finite (MarkedUnitaryLeviFactorsR6.unitaryLevi F K hquad a b) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hSU : BrauerRealisationInput (standardSU F K hquad n))
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)
  (input : ComplementConjugacyInputR3.PublishedInput)

variable (hq3 : n=3 → 2<Nat.card F)
  (hPure : UnitaryPureHCStatementR6.PureInductionStatement F K L hquad iK p psi h hb ht hJordan hGL hGU)
  (hMixed : UnitaryMixedHCOperatorStatementR6.MixedInductionStatement F K L hquad iK p psi h hb ht hJordan hGL hGU)
include hLang ht hs hdual homega hmon hE2 hEval hColumn hNat hCycles hOddCycles hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hn3 hq hGU hGUunip hKostka hsep hEx hres hpieri hClassical input hGL hsepGL hmn hq3 hPure hMixed in
/-- For the SAME original chi, four branches already give a full-stabilizer
matched pair; the remaining alternatives are exactly the two proper-Levi guards. -/
theorem original_standard_reduction
    (hBrauer : ∀ (G0 : Type) [Group G0] [Finite G0], BrauerRealisationInput G0) :
    letI : Group.IsPerfect (standardSU F K hquad n) := (hClassical F K hquad n hn3 hq3).1
    letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n) :=
      (hClassical F K hquad n hn3 hq3).2
    ∃ lam : ActualSourceScalarLabelsR5.UnitaryScalarLabels F L n,
    ∃ hAbove : Irr.LiesAbove (toGU F K hquad n) chi (U.character n hn lam),
      Nonempty (CyclotomicMatchedPairRealization (standardSU F K hquad n)
        chi.realization (automorphisms chi)) ∨
      ((∀ o, ∃ a, lam.val o = StaircaseYoungDiagramsR2.staircase a) ∧
       (¬ ∃ c : Lˣ, c ∈ support (weight L (inverseFrobenius F L) (commonLevel n) n lam) ∧
         ∀ x ∈ support (weight L (inverseFrobenius F L) (commonLevel n) n lam),
           c⁻¹ * x ∈ stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n lam)) ∧
       (SourceUnitaryActionOuterR7.projection F K hquad n
           (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) ∉
             StandardUnitaryStabilizerImageR7.image F K hquad n chi ∨
        ∃ hgraphE : SourceUnitaryActionOuterR7.projection F K hquad n
            (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) ∈
              StandardUnitaryStabilizerImageR7.image F K hquad n chi,
          let scalarData := TypeAUnitaryOriginalGraphScalarR44.exists_from_original_outer
            h hb hJordan hGU hsep F K L hquad iK hGrove p psi U hE2 n hn lam
              (U.character n hn lam) rfl chi hAbove hKL hn3 f hq hgraphE
          ∃ u : Lˣ, weight L (inverseFrobenius F L) (commonLevel n) n lam u ≠ 0 ∧
            u⁻¹ * ((Classical.choose scalarData).val * u⁻¹) ∉
              stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n lam))) := by
  classical
  letI : Group.IsPerfect (standardSU F K hquad n) := (hClassical F K hquad n hn3 hq3).1
  letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n) :=
    (hClassical F K hquad n hn3 hq3).2
  set_option backward.isDefEq.respectTransparency true in
    have hparam := SourceOriginalSeriesParametrizationR8.unitary_all_constituents
      h hb hJordan F L K hquad iK hGrove p psi U hE2 hGU hEx n hn V hEval hColumn
        hConjugacy hLang hCycles hOddCycles chi
  obtain ⟨lam, hAbove, _hseries⟩ := hparam
  refine ⟨lam, hAbove, ?_⟩
  by_cases hstairs : ∀ o, ∃ a, lam.val o = StaircaseYoungDiagramsR2.staircase a
  · by_cases horbit : ∃ c : Lˣ, c ∈ support (weight L (inverseFrobenius F L) (commonLevel n) n lam) ∧
        ∀ x ∈ support (weight L (inverseFrobenius F L) (commonLevel n) n lam),
          c⁻¹ * x ∈ stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n lam)
    · obtain ⟨c, hc, horbit⟩ := horbit
      by_cases hk1 : Nat.card (stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n lam)) = 1
      · obtain ⟨a, ha, hstable, hrank, hnative⟩ := SourceUnitaryPublishedSingletonConclusionR6.published_singleton_conclusion
          (h:=h) (hb:=hb) (hJordan:=hJordan) (hGU:=hGU) (hres:=hres) (ht:=ht) (F:=F) (L:=L) (p:=p) (psi:=psi) (U:=U) (hE2:=hE2) (n:=n) (hKL:=hKL) (hClassical:=hClassical) (hUnip:=hGUunip) (hm:=hKostka) (hn:=hn3) (lam:=lam) (rho:=(U.character n hn lam)) (hrho:=rfl) (hstairs:=hstairs) (c:=c) (hc:=hc) (horbit:=horbit) (hkcard:=hk1) (K:=K) (hquad:=hquad) (e:=iK) (hGrove:=hGrove) (hq:=hq3)
        obtain ⟨_, _, _, P, _⟩ := hnative (hBrauer _) (hBrauer _) chi hAbove
        exact Or.inl ⟨P⟩
      · have hkpos := ScalarLabelWeightedSupportR6.stabilizer_order_pos
          L (inverseFrobenius F L) (commonLevel n) n lam hn
        have hk2 : 2 ≤ Nat.card (stabilizer
            (weight L (inverseFrobenius F L) (commonLevel n) n lam)) := by omega
        obtain ⟨k, hkpos, hnative⟩ := SourceUnitaryPublishedUniformConclusionR6.published_uniform_conclusion
          (h:=h) (hb:=hb) (ht:=ht) (hs:=hs) (hdual:=hdual) (homega:=homega) (hmon:=hmon) (hJordan:=hJordan) (hGU:=hGU) (hGUunip:=hGUunip) (hKostka:=hKostka) (hsep:=hsep) (F:=F) (L:=L) (p:=p) (psi:=psi) (U:=U) (hE2:=hE2) (n:=n) (hKL:=hKL) (hClassical:=hClassical) (input:=input) (hn:=hn3) (lam:=lam) (rho:=(U.character n hn lam)) (hrho:=rfl) (hstairs:=hstairs) (c:=c) (hc:=hc) (horbit:=horbit) (hkcard:=hk2) (hSU:=hBrauer _) (K:=K) (hquad:=hquad) (e:=iK) (hGrove:=hGrove) (hq:=hq3)
        letI : NeZero k := ⟨hkpos.ne'⟩
        obtain ⟨horder, a, ha, hkp, hstable, hrank, t, ht0, htk, hphase, hnative⟩ := hnative
        obtain ⟨M0, eta0, hselect, _, _, _, _, _, P, _⟩ :=
          hnative (hBrauer _) (hBrauer _) chi hAbove
        exact Or.inl ⟨P⟩
    · have hnot := horbit
      by_cases hgraphE : SourceUnitaryActionOuterR7.projection F K hquad n
          (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) ∈
            StandardUnitaryStabilizerImageR7.image F K hquad n chi
      · have hcases := TypeAChosenGraphAlternativesR45.Unitary.original_residual_alternatives
          h hb hJordan hGU hsep F K L hquad iK hGrove p psi U hE2 n hn lam
            (U.character n hn lam) rfl chi hAbove hKL hn3 f hq hgraphE hstairs hnot
        rcases hcases with hMoved | hUnequal
        · exact Or.inr ⟨hstairs, hnot, Or.inr ⟨hgraphE, hMoved⟩⟩
        · obtain ⟨c0, a0, b0, hb0, hba, hprofile, hstable, hrank⟩ := hUnequal
          obtain ⟨k, hkpos, hnative⟩ := SourcePublishedUnequalProfileConclusionsR8.Unitary.unequal_profile_conclusion
              (h:=h) (hb:=hb) (ht:=ht) (hs:=hs) (hdual:=hdual) (homega:=homega) (hmon:=hmon) (hJordan:=hJordan) (hGU:=hGU) (hGUunip:=hGUunip) (hKostka:=hKostka) (hsep:=hsep) (F:=F) (L:=L) (p:=p) (psi:=psi) (U:=U) (hE2:=hE2) (n:=n) (lam:=lam) (rho:=(U.character n hn lam)) (hrho:=rfl) (c0:=c0) (a0:=a0) (b0:=b0) (hb0:=hb0) (hba:=hba) (hClassical:=hClassical) (input:=input) (hSU:=hBrauer _) (K:=K) (hquad:=hquad) (hGrove:=hGrove) (hn:=hn3) (hKL:=hKL) (hprofile:=hprofile) (hnot:=hnot) (e:=iK)
          letI : NeZero k := ⟨hkpos.ne'⟩
          obtain ⟨horder, c, a, b, ha, hbpos, hab, h2kp, hstable', hrank', t,
            hodd, ht0, htk, hphase, hnative⟩ := hnative
          obtain ⟨M0, eta0, hselect, _, _, _, _, _, P, _⟩ :=
            hnative (hBrauer _) (hBrauer _) chi hAbove
          exact Or.inl ⟨P⟩
      · exact Or.inr ⟨hstairs, hnot, Or.inl hgraphE⟩
  · have hnonSource : ∃ o, ∀ a, lam.val o ≠ StaircaseYoungDiagramsR2.staircase a := by
      simpa only [not_forall, not_exists] using hstairs
    have hnative := SourceUnitaryNonstaircaseConclusionR6.source_nonstaircase_conclusion
          (h:=h) (hb:=hb) (ht:=ht) (hJordan:=hJordan) (hGU:=hGU) (F:=F) (L:=L) (p:=p) (psi:=psi) (U:=U) (hE2:=hE2) (n:=n) (chi:=chi) (hKL:=hKL) (hClassical:=hClassical) (hn:=hn3) (K:=K) (hquad:=hquad) (e:=iK) (hGrove:=hGrove) (hq:=hq3) (hGL:=hGL) (hsepGL:=hsepGL) (hsepGU:=hsep) (hpieri:=hpieri) (hmn:=hmn) (hPure:=hPure) (hMixed:=hMixed) (alpha:=lam) (hnonSource:=hnonSource) (originalRho:=(U.character n hn lam)) (hrho:=rfl) (hchiSource:=hAbove)
    obtain ⟨_, _, _, _, P, _⟩ := hnative
      (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _) (hBrauer _)
    exact Or.inl ⟨P⟩

end Feit.TypeAUnitaryStandardReductionR45
