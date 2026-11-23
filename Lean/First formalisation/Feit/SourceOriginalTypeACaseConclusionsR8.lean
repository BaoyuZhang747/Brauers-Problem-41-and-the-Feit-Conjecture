import Feit.SourcePublishedStaircaseResidualConclusionsR8
import Feit.SourceOriginalSeriesParametrizationR8
import Feit.SourceLinearNonstaircaseConclusionR6
import Feit.SourceUnitaryNonstaircaseConclusionR6
import Feit.SourceLinearPublishedUniformConclusionR6
import Feit.SourceUnitaryPublishedUniformConclusionR6
import Feit.SourceLinearPublishedSingletonConclusionR6
import Feit.SourceUnitaryPublishedSingletonConclusionR6

/- One actual original label is chosen for every original irreducible chi.
Its original covering relation and SAME standard-series parameter are both
retained. Actual nonstaircase, single-orbit and residual alternatives then
carry the existing exact conclusions with their distinct Brauer quantifiers.
No branch conclusion or case-character comparison is an assumption. The
regular branches retain the explicit geometric-Levi/final matched-skew
boundary of the parent residual theorem. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

namespace Feit.SourceOriginalTypeACaseConclusionsR8.Linear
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
include hE2 hEval hColumn hNat hCycles hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hn3 hq hGL hGLunip hKostka hsep hEx hres hpieri hClassical input hSL hHC in
theorem all_constituents :
    letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin n) F) := (hClassical F n hn3).1
    letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n)) := (hClassical F n hn3).2
    ∃lam : ActualSourceScalarLabelsR5.LinearScalarLabels F L n,∃hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi (U.character n hn lam),
      pullbackIrr (GeometricSourceStandardRationalR8.linearEquiv F L n hn).symm chi∈series p psi V (GeometricSourceLinearTorusPairR7.datum F L n hn) false (GeometricSourceStandardDualR8.linearParameter F L n hn lam hLang) ∧
    fullAlgebraicCentralizerContained F L (SourceLinearConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) (SourceLinearCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam)) (SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn) ∧
    (∀(z : fixedTorus (scalarFrobenius F L) 1)(hgraph : ∀x,weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x),fullAlgebraicCentralizerContained F L (SourceLinearConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph) (SourceLinearCentralizerLangR7.graph_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph)) (SourceLinearSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam z hgraph hn)) ∧
    ((∃hnonSource : ∃o,∀a,lam.val o≠StaircaseYoungDiagramsR2.staircase a,
    let markedLabel := ScalarLabelTransposeR6.transpose
      L (scalarFrobenius F L) (commonLevel n) n lam
    let markedNonstaircase := (ScalarLabelTransposeR6.occurring_nonstaircase_iff
      L (scalarFrobenius F L) (commonLevel n) n lam).mpr hnonSource
    let canonicalAbove := (SourceLinearCharacterIdentificationR6.original_constituent_iff
      h hb hJordan hGL F L p psi U hE2 n (by omega) lam (U.character n hn lam) rfl chi).mp hAbove
    let upperDiagram := MarkedNonstaircaseChoiceR6.upper
      L (scalarFrobenius F L) (commonLevel n) n markedLabel markedNonstaircase
    let lowerDiagram := MarkedNonstaircaseChoiceR6.lower
      L (scalarFrobenius F L) (commonLevel n) n markedLabel markedNonstaircase
    let domino := MarkedNonstaircaseChoiceR6.domino
      L (scalarFrobenius F L) (commonLevel n) n markedLabel markedNonstaircase
    let occurs := MarkedNonstaircaseChoiceR6.occurs
      L (scalarFrobenius F L) (commonLevel n) n markedLabel markedNonstaircase
    let outsideDimension := outsideRank L (scalarFrobenius F L) (commonLevel n) n upperDiagram markedLabel
    let middleDimension := middleRank L (scalarFrobenius F L) (commonLevel n) n upperDiagram lowerDiagram markedLabel
    let rankBalance := (rank_balance L (scalarFrobenius F L) (commonLevel n) n upperDiagram lowerDiagram markedLabel domino).symm
    let canonicalRho := linearFull h hb hJordan hGL F L n (linearLabelsEquiv F L p psi n markedLabel)
    let blockChi := VirtualFiberProduct.pullbackIrr (specialEquiv F outsideDimension middleDimension n rankBalance) chi
    let blockAbove := (constituent_pullback F outsideDimension middleDimension n rankBalance canonicalRho chi).mpr canonicalAbove
    let blockEta := MarkedLinearOriginalSelectorR6.etaOriginal
      h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n upperDiagram lowerDiagram markedLabel domino occurs blockChi blockAbove
    ∀(hG : BrauerRealisationInput (ambient F outsideDimension middleDimension))
    (hP : BrauerRealisationInput (parabolic F outsideDimension middleDimension))
    (hN : BrauerRealisationInput (MarkedLinearPacketMatchingR6.special F outsideDimension middleDimension))
    (hC : BrauerRealisationInput (parabolicSpecial F outsideDimension middleDimension))
    (hL : BrauerRealisationInput (levi F outsideDimension middleDimension)),
    letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Index outsideDimension middleDimension) F) :=
      (classical_structure F outsideDimension middleDimension n rankBalance hClassical hn3).1
    letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Index outsideDimension middleDimension)) :=
      (classical_structure F outsideDimension middleDimension n rankBalance hClassical hn3).2
    ∀ (hOmega : BrauerRealisationInput (SourceLinearMatchedCasesR6.cover blockChi))
      (hLower : BrauerRealisationInput (SourceLinearMatchedCasesR6.coverLower blockChi
        (specialParabolic F outsideDimension middleDimension) blockEta)),
      sourceParabolic F outsideDimension middleDimension n rankBalance<⊤ ∧
      Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)≤sourceParabolic F outsideDimension middleDimension n rankBalance ∧
      (betaSource h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n markedLabel markedNonstaircase chi canonicalAbove).field=chi.field ∧
      (∃ theta : Irr (sourceLevi F outsideDimension middleDimension n rankBalance),
        betaSource h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n markedLabel markedNonstaircase chi canonicalAbove =
          OrdinarySurjectiveInflationR6.inflate
            (MarkedLinearSourceLeviEquivR6.leviProjection F outsideDimension middleDimension n rankBalance)
            (MarkedLinearSourceLeviEquivR6.leviProjection_surjective F outsideDimension middleDimension n rankBalance) theta) ∧
      ∃ Q : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin n) F)
        chi.realization (automorphisms chi),
        ∃ E : sourceParabolic F outsideDimension middleDimension n rankBalance ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient),
          (∀ u,Q.normalEquiv ⟨(E u).val,(E u).property.1⟩=u.val) ∧
          (∀ u,Q.pair.alpha.character (E u)=
            betaSource h hb ht hs homega hdual hJordan hGL hsep hpieri F L hHC p psi n markedLabel markedNonstaircase chi canonicalAbove u)) ∨
    (∃hstairs : ∀o,∃a,lam.val o=StaircaseYoungDiagramsR2.staircase a,
    ∃c : Lˣ,c∈WeightedScalarStabilizerR6.support (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∧
    (∀x∈WeightedScalarStabilizerR6.support (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam),c⁻¹*x∈WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam)) ∧
    ((Nat.card (WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))=1 ∧
    ∃ (a : ℕ) (ha : 2≤a) (hstable : Stable (scalarFrobenius F L) 1 c)
      (hrank : n=OrdinaryUniformTorusLabelR6.rank 1 a),
      let theta := SourceLinearStaircaseCharacterR3.character h hb hJordan hGLunip hres F L a ha
      let M := SourceLinearStaircaseIsotypicR3.lower F (uniformLengths 1 a) p
      let beta := SourceLinearStaircaseIsotypicR3.beta F (uniformLengths 1 a) p theta
        (SourceLinearUnipotentStaircaseR3.original_multiplicity h hb hJordan hGLunip hres ht hKostka F L p a ha)
      let e0 := (SourceSingletonStaircaseCoordinatesR6.linearEquiv F a).trans
        (linearSpecialRankEquiv F hrank).symm
      let M0 := upper e0 M
      let beta0 := eta e0 M beta
      letI : Group.IsPerfect (SourceLinearStaircaseIsotypicR3.Ambient F (uniformLengths 1 a)) :=
        (SourceStaircaseClassicalStructureR6.linear_structure F a hClassical ha).1
      letI : IsSimpleGroup (SourceLinearStaircaseIsotypicR3.Ambient F (uniformLengths 1 a) ⧸
        Subgroup.center (SourceLinearStaircaseIsotypicR3.Ambient F (uniformLengths 1 a))) :=
        (SourceStaircaseClassicalStructureR6.linear_structure F a hClassical ha).2
      ∀ (hOmega : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.cover a F theta))
        (hLower : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.coverLower a F p theta))
        (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)),
        Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
          (U.character n hn lam) →
        chi.field=⊥ ∧ M0<⊤ ∧ beta0.field=cyclotomicField p ∧
        ∃ P : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin n) F)
            chi.realization (automorphisms chi),
          P.pair.alpha.field=cyclotomicField p ∧
          ∃ E : M0 ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
            (∀m,P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
            (∀m,P.pair.alpha.character (E m)=beta0 m)) ∨
    (2≤Nat.card (WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam)) ∧
    ∃ (k : ℕ) (hkpos : 0<k),
      letI : NeZero k := ⟨hkpos.ne'⟩
      ∃ (horder : k=Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam)))
        (a : ℕ) (ha : 0<a) (hkp : k.Coprime p)
        (hstable : Stable (scalarFrobenius F L) k c) (hrank : n=OrdinaryUniformTorusLabelR6.rank k a) (t : ℤ),
        0≤t ∧ t<(k:ℤ) ∧
        (psi c).val^((Nat.card F:ℤ)-1)=ScalarRootJoinCongruenceR3.primitiveUnit k^t ∧
        let rho0 := linearRho h hb hJordan hGL F L (OrdinaryUniformTorusLabelR6.rank k a) (OrdinaryUniformTorusLabelR6.rank_pos ha) p psi
          (OrdinaryUniformActualLabelsR6.linearScalarLabel F L p psi k hkp c a ha hstable)
        let total := SourceUniformLinearMultiplicityOneR6.total_eta_multiplicity_one
          h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka F L p psi k hkp c a ha hstable
        let theta := OrdinarySelectedCharacterR6.selected Matrix.SpecialLinearGroup.toGL
          (Subgroup.subtype (OrdinaryUniformSelectorCoordinatesR6.linearUpper F k a)) rho0 (OrdinaryUniformSelectorCoordinatesR6.linearEta F k a p) total
        let r := Nat.gcd k (Nat.card F-1) / Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs
        letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (OrdinaryUniformTorusLabelR6.rank k a)) F) :=
          (hClassical F (OrdinaryUniformTorusLabelR6.rank k a) (by omega)).1
        letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (OrdinaryUniformTorusLabelR6.rank k a))) :=
          (hClassical F (OrdinaryUniformTorusLabelR6.rank k a) (by omega)).2
        ∀ (hOmega : BrauerRealisationInput (cover theta))
          (hLower : BrauerRealisationInput (coverLower theta (OrdinaryUniformSelectorCoordinatesR6.linearUpper F k a) (OrdinaryUniformSelectorCoordinatesR6.linearEta F k a p)))
          (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)),
          Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
            (U.character n hn lam) →
          ∃ (U : Subgroup (Matrix.SpecialLinearGroup (Fin n) F)) (eta0 : Irr U)
            (hselect : characterInnerProduct (eta0 : U → ℂ)
              (chi.realization.representation.character ∘ U.subtype)=1),
            let M := originalLower U eta0
            let beta0 := SourceSelectorCoverR2.beta chi.realization.representation U eta0 hselect
            eta0.field=cyclotomicField p ∧
            Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)≤M ∧ M<⊤ ∧
            beta0.field=cyclotomicField r ⊔ cyclotomicField p ∧
            (∀ z : Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F),
              beta0 (centerInclusion U eta0 z)/beta0 1=chi z.val/chi 1) ∧
            ∃ P : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin n) F)
                chi.realization (automorphisms chi),
              ∃ E : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
                (∀ m, P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
                (∀ m, P.pair.alpha.character (E m)=beta0 m) ∧
                P.pair.alpha.field=chi.field ⊔ cyclotomicField p ∧
                P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p ∧
                (p=2 → chi.field=cyclotomicField r ∧ P.pair.alpha.field=cyclotomicField r)))) ∨
    (∃hstairs : ∀o,∃a,lam.val o=StaircaseYoungDiagramsR2.staircase a,
    ∃hnot : ¬∃c : Lˣ,c∈WeightedScalarStabilizerR6.support (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∧
      ∀x∈WeightedScalarStabilizerR6.support (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam),c⁻¹*x∈WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam),
    (
    let weights := ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam
    let fibers := SourceLinearCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam
    let datum := SourceLinearConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers
    let parameter := SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn
    let upperEquiv := SourceLinearConcretePrimalR7.standardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang 
    let lowerEquiv := SourceLinearConcretePrimalR7.lowerStandardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang 
    let lowerGroup := rationalM F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang  weights
    let inclusionSquare := SourceLinearConcretePrimalR7.lower_inclusion F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang 
    let fieldStep := f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)
    let regularExtension := StandardLinearRegularExtensionR8.Extension F n p
    let regularAction := StandardLinearRegularExtensionR8.action F n p
    StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n))∉StandardLinearStabilizerImageR7.image F (Fin n) chi ∧
    SourceLinearRationalCentralizerR6.rationalGL F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang<⊤ ∧
    FullProjectiveCentralizerR6.fullCentralizer F (Fin n) (SourceLinearLangChoiceR6.sourcePoint F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang)≤SourceLinearRationalCentralizerR6.rationalGL F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang ∧
    lowerGroup<⊤ ∧
    ∃b : Bool,∃c : fixedTorus (scalarFrobenius F L) 1,∃hc : ∀x,weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p fieldStep) x)=weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x,
    let a := SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b fieldStep c hc hLang
    let t := SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b fieldStep c hc hLang
    let B0 := SourceLinearRegularWordCoverR8.B0 F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang weights p a t
    let lact := SourceLinearOrbitRegularCovarianceR8.lowerHom F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang psi V hCovariance hConjugacy hEquivariance b b fieldStep fieldStep c c hc hc
    ∃beta : Irr lowerGroup,
    (pullbackIrr lowerEquiv beta∈series p psi V datum true parameter ∧
      (∀g,chi (upperEquiv g)=(sign p psi V datum*V.induction datum (pullbackIrr lowerEquiv beta).closureValue g : ℂ)) ∧
      chi.field≤beta.field ∧
      (∀gamma : Irr lowerGroup,pullbackIrr lowerEquiv gamma∈series p psi V datum true parameter →
        (∀g,chi (upperEquiv g)=(sign p psi V datum*V.induction datum (pullbackIrr lowerEquiv gamma).closureValue g : ℂ)) →gamma=beta) ∧
      (∀(g : SpecialLinearGroup (Fin n) F)(hg : ClassicalSpecialNormalizerR7.specialNormalizes F L datum ((upperEquiv).symm g)),
        Irr.automorphism (ClassicalDLOriginalNormalizerActionR7.action F L datum (SpecialLinearGroup (Fin n) F) lowerGroup upperEquiv lowerEquiv inclusionSquare g hg) beta=beta ↔g∈lowerGroup) ∧
      (∀x : B0,Irr.automorphism (regularAction x.val) chi=chi ↔Irr.automorphism (lact x) beta=beta) ∧
      RegularExtensionCharacterStabilizersR8.betaStabilizer regularExtension lowerGroup B0 lact beta=
        SourceLinearRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang weights p chi a t ∧
      SourceLinearRegularCharacterCoverR8.A F n p chi a t=
        (StandardLinearRegularExtensionR8.special F n p).range⊔
          RegularExtensionCharacterStabilizersR8.betaStabilizer regularExtension lowerGroup B0 lact beta) ∧
    (SourceLinearRegularCharacterCoverR8.A F n p chi a t).map regularAction=SelectorStabilizerGeometryR2.automorphisms chi ∧
    (SourceLinearRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang weights p chi a t).comap (StandardLinearRegularExtensionR8.special F n p)=lowerGroup ∧
    StandardLinearRegularExtensionR8.scalars F n p≤SourceLinearRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang weights p chi a t ∧
    Subgroup.centralizer ((StandardLinearRegularExtensionR8.special F n p).range : Set regularExtension)⊓(SourceLinearRegularCharacterCoverR8.A F n p chi a t)=StandardLinearRegularExtensionR8.scalars F n p) ∨ (
    ∃g : GeneralLinearGroup (Fin n) F,∃hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*StandardLinearAutomorphismsR3.graph F (Fin n)) chi=chi,
    ∃z : fixedTorus (scalarFrobenius F L) 1,
      (∀x,ScalarLabelPointExtensionR6.pointLabel L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (z.val*x⁻¹)=ScalarLabelPointExtensionR6.pointLabel L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x) ∧
    ∃hgraph : ∀x,weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x,
    ∃a0 : Lˣ,a0∈WeightedScalarStabilizerR6.support (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∧
      a0⁻¹*(z.val*a0⁻¹)∉WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∧
    SourceLinearRationalGraphSubgroupR6.subgroupL F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang z.val hgraph<⊤ ∧
    FullProjectiveCentralizerR6.fullCentralizer F (Fin n) (SourceLinearLangChoiceR6.sourcePoint F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang)≤SourceLinearRationalGraphSubgroupR6.subgroupL F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang z.val hgraph ∧
    let weights := ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph
    let fibers := SourceLinearCentralizerLangR7.graph_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph
    let datum := SourceLinearConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers
    let parameter := SourceLinearSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam z hgraph hn
    let upperEquiv := SourceLinearConcretePrimalR7.standardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang 
    let lowerEquiv := SourceLinearConcretePrimalR7.lowerStandardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang 
    let lowerGroup := rationalM F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang  weights
    let inclusionSquare := SourceLinearConcretePrimalR7.lower_inclusion F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang 
    let graphClass := (StandardLinearStabilizerImageR7.pure_graph_mem_iff F (Fin n) p hKL (by simpa using hn3) chi).mpr ⟨g,hfix⟩
    let fieldStep := f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa using hn3) chi)
    let regularExtension := StandardLinearRegularExtensionR8.Extension F n p
    let regularAction := StandardLinearRegularExtensionR8.action F n p
    lowerGroup<⊤ ∧
    ∃c1 : fixedTorus (scalarFrobenius F L) 1,∃hc1 : ∀x,weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p fieldStep) x)=weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x,
    ∃c2 : fixedTorus (scalarFrobenius F L) 1,∃hc2 : ∀x,weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x,
    let a := SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false fieldStep c1 hc1 hLang
    let t := SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 c2 hc2 hLang
    let B0 := SourceLinearRegularWordCoverR8.B0 F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang weights p a t
    let lact := SourceLinearMixedRegularCovarianceR8.lowerHom F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang z hgraph psi V hCovariance hConjugacy hEquivariance false true fieldStep 0 c1 c2 hc1 hc2
    ∃beta : Irr lowerGroup,
    (pullbackIrr lowerEquiv beta∈series p psi V datum true parameter ∧
      (∀g,chi (upperEquiv g)=(sign p psi V datum*V.induction datum (pullbackIrr lowerEquiv beta).closureValue g : ℂ)) ∧
      chi.field≤beta.field ∧
      (∀gamma : Irr lowerGroup,pullbackIrr lowerEquiv gamma∈series p psi V datum true parameter →
        (∀g,chi (upperEquiv g)=(sign p psi V datum*V.induction datum (pullbackIrr lowerEquiv gamma).closureValue g : ℂ)) →gamma=beta) ∧
      (∀(g : SpecialLinearGroup (Fin n) F)(hg : ClassicalSpecialNormalizerR7.specialNormalizes F L datum ((upperEquiv).symm g)),
        Irr.automorphism (ClassicalDLOriginalNormalizerActionR7.action F L datum (SpecialLinearGroup (Fin n) F) lowerGroup upperEquiv lowerEquiv inclusionSquare g hg) beta=beta ↔g∈lowerGroup) ∧
      (∀x : B0,Irr.automorphism (regularAction x.val) chi=chi ↔Irr.automorphism (lact x) beta=beta) ∧
      RegularExtensionCharacterStabilizersR8.betaStabilizer regularExtension lowerGroup B0 lact beta=
        SourceLinearRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang weights p chi a t ∧
      SourceLinearRegularCharacterCoverR8.A F n p chi a t=
        (StandardLinearRegularExtensionR8.special F n p).range⊔
          RegularExtensionCharacterStabilizersR8.betaStabilizer regularExtension lowerGroup B0 lact beta) ∧
    (SourceLinearRegularCharacterCoverR8.A F n p chi a t).map regularAction=SelectorStabilizerGeometryR2.automorphisms chi ∧
    (SourceLinearRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang weights p chi a t).comap (StandardLinearRegularExtensionR8.special F n p)=lowerGroup ∧
    StandardLinearRegularExtensionR8.scalars F n p≤SourceLinearRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang weights p chi a t ∧
    Subgroup.centralizer ((StandardLinearRegularExtensionR8.special F n p).range : Set regularExtension)⊓(SourceLinearRegularCharacterCoverR8.A F n p chi a t)=StandardLinearRegularExtensionR8.scalars F n p) ∨ (
    ∃c0 : Lˣ,∃a0 b0 : ℕ,∃hb0 : 0<b0,∃hba : b0<a0,
      ScalarLabelPointExtensionR6.pointLabel L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam=FiniteSourceTwoColourTorusR6.scalarColour
        (Nat.card (WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))) c0 a0 b0 ∧
      OrdinaryUniformRootCosetR6.Stable (scalarFrobenius F L)
        (Nat.card (WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))) c0 ∧
      n=Nat.card (WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))*(a0*(a0+1)/2+b0*(b0+1)/2) ∧
    ∃ (k : ℕ) (hkpos : 0<k),
      letI : NeZero k := ⟨hkpos.ne'⟩
      ∃ (horder : k=Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam)))
        (c0 : Lˣ) (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a)
        (h2kp : (2*k).Coprime p)
        (hstable : Stable (scalarFrobenius F L) k c0) (hrank : n=FiniteSourceTwoColourTorusR6.rank k a b) (t : ℤ),
        Odd (Nat.card F) ∧ 0≤t ∧ t<(k:ℤ) ∧
        (psi c0).val^((Nat.card F:ℤ)-1)=ScalarRootJoinCongruenceR3.primitiveUnit k^t ∧
        let rho0 := linearRho h hb hJordan hGL F L (FiniteSourceTwoColourTorusR6.rank k a b) (FiniteSourceTwoColourTorusR6.rank_pos ha hbpos) p psi
          (SourcePacketTwoColourR6.linearScalarLabel F L p psi k h2kp c0 a b ha hbpos hstable)
        let total := SourceUnequalLinearMultiplicityOneR6.total_eta_multiplicity_one
          h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka F L p psi k h2kp c0 a b ha hbpos hab hstable
        let theta := OrdinarySelectedCharacterR6.selected Matrix.SpecialLinearGroup.toGL
          (Subgroup.subtype (OrdinaryUnequalSelectorCoordinatesR6.linearUpper F k a b hab)) rho0 (OrdinaryUnequalSelectorCoordinatesR6.linearEta F k a b hab p) total
        let r := Nat.gcd k (Nat.card F-1) / Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs
        letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (FiniteSourceTwoColourTorusR6.rank k a b)) F) :=
          (hClassical F (FiniteSourceTwoColourTorusR6.rank k a b) (by omega)).1
        letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (FiniteSourceTwoColourTorusR6.rank k a b))) :=
          (hClassical F (FiniteSourceTwoColourTorusR6.rank k a b) (by omega)).2
        ∀ (hOmega : BrauerRealisationInput (cover theta))
          (hLower : BrauerRealisationInput (coverLower theta (OrdinaryUnequalSelectorCoordinatesR6.linearUpper F k a b hab) (OrdinaryUnequalSelectorCoordinatesR6.linearEta F k a b hab p)))
          (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)),
          Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
            (U.character n hn lam) →
          ∃ (U : Subgroup (Matrix.SpecialLinearGroup (Fin n) F)) (eta0 : Irr U)
            (hselect : characterInnerProduct (eta0 : U → ℂ)
              (chi.realization.representation.character ∘ U.subtype)=1),
            let M := originalLower U eta0
            let beta0 := SourceSelectorCoverR2.beta chi.realization.representation U eta0 hselect
            eta0.field=cyclotomicField p ∧
            Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)≤M ∧ M<⊤ ∧
            beta0.field=cyclotomicField r ⊔ cyclotomicField p ∧
            (∀ z : Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F),
              beta0 (centerInclusion U eta0 z)/beta0 1=chi z.val/chi 1) ∧
            ∃ P : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin n) F)
                chi.realization (automorphisms chi),
              ∃ E : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
                (∀ m, P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
                (∀ m, P.pair.alpha.character (E m)=beta0 m) ∧
                P.pair.alpha.field=chi.field ⊔ cyclotomicField p ∧
                P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p))) := by
  letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin n) F) := (hClassical F n hn3).1
  letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n)) := (hClassical F n hn3).2
  set_option backward.isDefEq.respectTransparency true in
    have hparam := SourceOriginalSeriesParametrizationR8.linear_all_constituents h hb hJordan F L p psi U hE2 hGL hEx n hn V hEval hColumn hConjugacy hLang hCycles chi
  obtain ⟨lam,hAbove,hseries⟩ := hparam
  have hOrbit : fullAlgebraicCentralizerContained F L (SourceLinearConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) (SourceLinearCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam)) (SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn) := SourceLinearOrbitSimultaneousDualR7.lower_full_algebraic F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn
  have hGraph : ∀(z : fixedTorus (scalarFrobenius F L) 1)(hgraph : ∀x,weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x),fullAlgebraicCentralizerContained F L (SourceLinearConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph) (SourceLinearCentralizerLangR7.graph_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph)) (SourceLinearSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam z hgraph hn) := by
    intro z hgraph
    exact SourceLinearSimultaneousDualR7.lower_full_algebraic F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam z hgraph hn
  refine ⟨lam,hAbove,hseries,hOrbit,hGraph,?_⟩
  by_cases hstairs : ∀o,∃a,lam.val o=StaircaseYoungDiagramsR2.staircase a
  · by_cases horbit : ∃c : Lˣ,c∈WeightedScalarStabilizerR6.support (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∧
        ∀x∈WeightedScalarStabilizerR6.support (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam),c⁻¹*x∈WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam)
    · obtain ⟨c,hc,horbit⟩ := horbit
      refine Or.inr (Or.inl ⟨hstairs,c,hc,horbit,?_⟩)
      by_cases hk1 : Nat.card (WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))=1
      · refine Or.inl ⟨hk1,?_⟩
        exact SourceLinearPublishedSingletonConclusionR6.published_singleton_conclusion
          (h:=h) (hb:=hb) (hJordan:=hJordan) (hGL:=hGL) (hres:=hres) (ht:=ht) (F:=F) (L:=L) (p:=p) (psi:=psi) (U:=U) (hE2:=hE2) (n:=n) (hKL:=hKL) (hClassical:=hClassical) (hUnip:=hGLunip) (hm:=hKostka) (hn:=hn3) (lam:=lam) (rho:=(U.character n hn lam)) (hrho:=rfl) (hstairs:=hstairs) (c:=c) (hc:=hc) (horbit:=horbit) (hkcard:=hk1)
      · have hkpos := ScalarLabelWeightedSupportR6.stabilizer_order_pos L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam hn
        have hk2 : 2≤Nat.card (WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam)) := by omega
        refine Or.inr ⟨hk2,?_⟩
        exact SourceLinearPublishedUniformConclusionR6.published_uniform_conclusion
          (h:=h) (hb:=hb) (ht:=ht) (hs:=hs) (hdual:=hdual) (homega:=homega) (hmon:=hmon) (hJordan:=hJordan) (hGL:=hGL) (hGLunip:=hGLunip) (hKostka:=hKostka) (hsep:=hsep) (F:=F) (L:=L) (p:=p) (psi:=psi) (U:=U) (hE2:=hE2) (n:=n) (hKL:=hKL) (hClassical:=hClassical) (input:=input) (hn:=hn3) (lam:=lam) (rho:=(U.character n hn lam)) (hrho:=rfl) (hstairs:=hstairs) (c:=c) (hc:=hc) (horbit:=horbit) (hkcard:=hk2) (hSL:=hSL)
    · have hnot := horbit
      refine Or.inr (Or.inr ⟨hstairs,hnot,?_⟩)
      exact SourcePublishedStaircaseResidualConclusionsR8.Linear.alternatives
          (h:=h) (hb:=hb) (ht:=ht) (hs:=hs) (hdual:=hdual) (homega:=homega) (hmon:=hmon) (hJordan:=hJordan) (hGL:=hGL) (hGLunip:=hGLunip) (hKostka:=hKostka) (hsep:=hsep) (F:=F) (L:=L) (p:=p) (n:=n) (hn:=hn) (hLang:=hLang) (hCycles:=hCycles) (psi:=psi) (V:=V) (U:=U) (hE2:=hE2) (hEval:=hEval) (hColumn:=hColumn) (hNat:=hNat) (hSigned:=hSigned) (hGalois:=hGalois) (hCovariance:=hCovariance) (hPartition:=hPartition) (hConjugacy:=hConjugacy) (hEquivariance:=hEquivariance) (hNormalizer:=hNormalizer) (hLift:=hLift) (hAmbient:=hAmbient) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (hClassical:=hClassical) (input:=input) (lam:=lam) (rho:=(U.character n hn lam)) (hrho:=rfl) (hchi:=hAbove) (hstairs:=hstairs) (hnot:=hnot) (hSL:=hSL)
  · have hnonSource : ∃o,∀a,lam.val o≠StaircaseYoungDiagramsR2.staircase a := by
      simpa only [not_forall,not_exists] using hstairs
    refine Or.inl ⟨hnonSource,?_⟩
    exact SourceLinearNonstaircaseConclusionR6.source_nonstaircase_conclusion
          (h:=h) (hb:=hb) (ht:=ht) (hs:=hs) (homega:=homega) (hdual:=hdual) (hJordan:=hJordan) (hGL:=hGL) (hsep:=hsep) (F:=F) (L:=L) (p:=p) (psi:=psi) (U:=U) (hE2:=hE2) (n:=n) (chi:=chi) (hKL:=hKL) (hClassical:=hClassical) (hn:=hn3) (hpieri:=hpieri) (hHC:=hHC) (alpha:=lam) (hnonSource:=hnonSource) (originalRho:=(U.character n hn lam)) (hrho:=rfl) (hchiSource:=hAbove)

end Feit.SourceOriginalTypeACaseConclusionsR8.Linear

namespace Feit.SourceOriginalTypeACaseConclusionsR8.Unitary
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
include hE2 hEval hColumn hNat hCycles hOddCycles hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hn3 hq hGU hGUunip hKostka hsep hEx hres hpieri hClassical input hSU hGL hsepGL hmn hq3 hPure hMixed in
theorem all_constituents :
    letI : Group.IsPerfect (standardSU F K hquad n) := (hClassical F K hquad n hn3 hq3).1
    letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n) := (hClassical F K hquad n hn3 hq3).2
    ∃lam : ActualSourceScalarLabelsR5.UnitaryScalarLabels F L n,∃hAbove : Irr.LiesAbove (toGU F K hquad n) chi (U.character n hn lam),
      pullbackIrr (GeometricSourceStandardRationalR8.unitaryEquiv F L n hn K hquad iK).symm chi∈series p psi V (GeometricSourceUnitaryTorusPairR8.datum F L n hn) false (GeometricSourceStandardDualR8.unitaryParameter F L n hn K hquad iK lam hLang) ∧
    fullAlgebraicCentralizerContained F L (SourceUnitaryConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) (SourceUnitaryCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam)) (SourceUnitaryOrbitSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn) ∧
    (∀(z : fixedTorus (inverseFrobenius F L) 1)(hgraph : ∀x,weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x),fullAlgebraicCentralizerContained F L (SourceUnitaryConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph) (SourceUnitaryCentralizerLangR7.graph_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph)) (SourceUnitarySimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam z hgraph hn)) ∧
    ((∃hnonSource : ∃o,∀a,lam.val o≠StaircaseYoungDiagramsR2.staircase a,
    let markedLabel := ScalarLabelTransposeR6.transpose
      L (inverseFrobenius F L) (commonLevel n) n lam
    let markedNonstaircase := (ScalarLabelTransposeR6.occurring_nonstaircase_iff
      L (inverseFrobenius F L) (commonLevel n) n lam).mpr hnonSource
    let upperDiagram := MarkedNonstaircaseChoiceR6.upper
      L (inverseFrobenius F L) (commonLevel n) n markedLabel markedNonstaircase
    let lowerDiagram := MarkedNonstaircaseChoiceR6.lower
      L (inverseFrobenius F L) (commonLevel n) n markedLabel markedNonstaircase
    let domino := MarkedNonstaircaseChoiceR6.domino
      L (inverseFrobenius F L) (commonLevel n) n markedLabel markedNonstaircase
    let occurs := MarkedNonstaircaseChoiceR6.occurs
      L (inverseFrobenius F L) (commonLevel n) n markedLabel markedNonstaircase
    let outsideDimension := outsideRank L (inverseFrobenius F L) (commonLevel n) n upperDiagram markedLabel
    let middleDimension := middleRank L (inverseFrobenius F L) (commonLevel n) n upperDiagram lowerDiagram markedLabel
    let canonicalRho := standardCharacter h hb hJordan hGU F K L hquad iK p psi n upperDiagram lowerDiagram markedLabel domino
    let leviRho := leviCharacter h hb hJordan hGL hGU F K L hquad iK p psi n upperDiagram lowerDiagram markedLabel domino
    let twistPairing := MarkedUnitaryMixedHCSourceR6.quotient_pairing
      F K L hquad iK p psi h hb ht hpieri hmn hJordan hGL hGU hsep hPure hMixed
      n upperDiagram lowerDiagram markedLabel domino occurs
    let rankBalance := (rank_balance L (inverseFrobenius F L) (commonLevel n) n upperDiagram lowerDiagram markedLabel domino).symm
    let canonicalUpper := unitaryFull h hb hJordan hGU F K L hquad iK n (unitaryLabelsEquiv F L p psi n markedLabel)
    let canonicalAbove := (SourceUnitaryCharacterIdentificationR6.original_constituent_iff
      h hb hJordan hGU F K L hquad iK hGrove p psi U hE2 n (by omega) lam
      (U.character n hn lam) rfl chi).mp hAbove
    let blockChi := VirtualFiberProduct.pullbackIrr (specialEquiv F K hquad outsideDimension middleDimension n rankBalance) chi
    let blockAbove := (constituent_pullback F K hquad outsideDimension middleDimension n rankBalance canonicalUpper chi).mpr canonicalAbove
    let blockEta := MarkedUnitaryOriginalSelectorR6.etaOriginal
      h hb hJordan hGL hGU hsepGL hsep F K L hquad iK p psi n upperDiagram lowerDiagram markedLabel domino occurs twistPairing blockChi blockAbove
    ∀(hG : BrauerRealisationInput (standardGU F K hquad (2*outsideDimension+middleDimension)))
    (hP : BrauerRealisationInput (standardParabolic F K hquad outsideDimension middleDimension))
    (hN : BrauerRealisationInput (MarkedUnitaryStandardPacketGeometryR6.special F K hquad outsideDimension middleDimension))
    (hC : BrauerRealisationInput (MarkedUnitaryStandardPacketGeometryR6.parabolicSpecial F K hquad outsideDimension middleDimension))
    (hL : BrauerRealisationInput (MarkedUnitaryLeviFactorsR6.unitaryLevi F K hquad outsideDimension middleDimension)),
    letI : Group.IsPerfect (standardSU F K hquad (2*outsideDimension+middleDimension)) :=
      (classical_structure F K hquad outsideDimension middleDimension n rankBalance hClassical hn3 hq3).1
    letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (2*outsideDimension+middleDimension)) :=
      (classical_structure F K hquad outsideDimension middleDimension n rankBalance hClassical hn3 hq3).2
    ∀ (hOmega : BrauerRealisationInput (MarkedUnitaryOriginalSelectorR6.cover blockChi))
      (hLower : BrauerRealisationInput (MarkedUnitaryOriginalSelectorR6.coverLower blockChi
        (standardSpecialParabolic F K hquad outsideDimension middleDimension) blockEta)),
      sourceParabolic F K hquad outsideDimension middleDimension n rankBalance<⊤ ∧
      Subgroup.center (standardSU F K hquad n)≤sourceParabolic F K hquad outsideDimension middleDimension n rankBalance ∧
      (MarkedUnitaryGeneralNonstaircaseConclusionR6.betaSource h hb ht hpieri hmn hJordan hGL hGU hsepGL hsep F K L hquad iK p psi hPure hMixed n markedLabel markedNonstaircase chi canonicalAbove).field=chi.field ∧
      (∃ theta : Irr (sourceLevi F K hquad outsideDimension middleDimension n rankBalance),
        MarkedUnitaryGeneralNonstaircaseConclusionR6.betaSource h hb ht hpieri hmn hJordan hGL hGU hsepGL hsep F K L hquad iK p psi hPure hMixed n markedLabel markedNonstaircase chi canonicalAbove =
          OrdinarySurjectiveInflationR6.inflate
            (MarkedUnitarySourceLeviEquivR6.leviProjection F K hquad outsideDimension middleDimension n rankBalance)
            (MarkedUnitarySourceLeviEquivR6.leviProjection_surjective F K hquad outsideDimension middleDimension n rankBalance) theta) ∧
      ∃ Q : CyclotomicMatchedPairRealization (standardSU F K hquad n)
        chi.realization (automorphisms chi),
        ∃ E : sourceParabolic F K hquad outsideDimension middleDimension n rankBalance ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient),
          (∀ u,Q.normalEquiv ⟨(E u).val,(E u).property.1⟩=u.val) ∧
          (∀ u,Q.pair.alpha.character (E u)=
            MarkedUnitaryGeneralNonstaircaseConclusionR6.betaSource h hb ht hpieri hmn hJordan hGL hGU hsepGL hsep F K L hquad iK p psi hPure hMixed n markedLabel markedNonstaircase chi canonicalAbove u)) ∨
    (∃hstairs : ∀o,∃a,lam.val o=StaircaseYoungDiagramsR2.staircase a,
    ∃c : Lˣ,c∈WeightedScalarStabilizerR6.support (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∧
    (∀x∈WeightedScalarStabilizerR6.support (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam),c⁻¹*x∈WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam)) ∧
    ((Nat.card (WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))=1 ∧
    ∃ (a : ℕ) (ha : 2≤a) (hstable : Stable (inverseFrobenius F L) 1 c)
      (hrank : n=OrdinaryUniformTorusLabelR6.rank 1 a),
      let theta := SourceUnitaryUnipotentStaircaseR3.character h hb hJordan hGUunip hres F K L hquad iK a ha
      let M := StandardUnitaryStaircaseIsotypicR3.lower F K hquad (uniformLengths 1 a) p
      let beta := StandardUnitaryStaircaseIsotypicR3.beta F K hquad (uniformLengths 1 a) p theta
        (SourceUnitaryUnipotentStaircaseR3.multiplicity_one h hb hJordan hGUunip hres F K L hquad iK a ha ht hKostka p)
      let e0 := (SourceSingletonStaircaseCoordinatesR6.unitaryEquiv F K hquad a).trans
        (unitarySpecialRankEquiv F K hquad hrank).symm
      let M0 := upper e0 M
      let beta0 := eta e0 M beta
      letI : Group.IsPerfect (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths 1 a)) :=
        (SourceStaircaseClassicalStructureR6.unitary_structure F K hquad a hClassical ha (by intro hd; exact hq3 (hrank.trans ((SourceSingletonStaircaseCoordinatesR6.rank_one a).trans hd)))).1
      letI : IsSimpleGroup (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths 1 a) ⧸
        Subgroup.center (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths 1 a))) :=
        (SourceStaircaseClassicalStructureR6.unitary_structure F K hquad a hClassical ha (by intro hd; exact hq3 (hrank.trans ((SourceSingletonStaircaseCoordinatesR6.rank_one a).trans hd)))).2
      ∀ (hOmega : BrauerRealisationInput (SourceUnitaryStaircaseSelectorR3.cover a F K hquad theta))
        (hLower : BrauerRealisationInput (SourceUnitaryStaircaseSelectorR3.coverLower a F K hquad p theta))
        (chi : Irr (standardSU F K hquad n)),
        Irr.LiesAbove (toGU F K hquad n) chi
          (U.character n hn lam) →
        chi.field=⊥ ∧ M0<⊤ ∧ beta0.field=cyclotomicField p ∧
        ∃ P : CyclotomicMatchedPairRealization (standardSU F K hquad n)
            chi.realization (automorphisms chi),
          P.pair.alpha.field=cyclotomicField p ∧
          ∃ E : M0 ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
            (∀m,P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
            (∀m,P.pair.alpha.character (E m)=beta0 m)) ∨
    (2≤Nat.card (WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam)) ∧
    ∃ (k : ℕ) (hkpos : 0<k),
      letI : NeZero k := ⟨hkpos.ne'⟩
      ∃ (horder : k=Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam)))
        (a : ℕ) (ha : 0<a) (hkp : k.Coprime p)
        (hstable : Stable (inverseFrobenius F L) k c) (hrank : n=OrdinaryUniformTorusLabelR6.rank k a) (t : ℤ),
        0≤t ∧ t<(k:ℤ) ∧
        (psi c).val^(-(Nat.card F:ℤ)-1)=ScalarRootJoinCongruenceR3.primitiveUnit k^t ∧
        let rho0 := unitaryRho h hb hJordan hGU F K L hquad iK (OrdinaryUniformTorusLabelR6.rank k a) (OrdinaryUniformTorusLabelR6.rank_pos ha) p psi
          (OrdinaryUniformActualLabelsR6.unitaryScalarLabel F L p psi k hkp c a ha hstable)
        let total := SourceUniformUnitaryMultiplicityR6.total_multiplicity_one
          h hb ht hs hdual homega hmon hJordan hGUunip hKostka F K L hquad iK p psi k hkp c a ha hstable hGU
        let theta := OrdinarySelectedCharacterR6.selected (toGU F K hquad (OrdinaryUniformTorusLabelR6.rank k a))
          (Subgroup.subtype (OrdinaryUniformSelectorCoordinatesR6.unitaryUpper F K hquad k a)) rho0 (OrdinaryUniformSelectorCoordinatesR6.unitaryEta F K hquad k a p) total
        let r := Nat.gcd k (Nat.card F+1) / Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs
        letI : Group.IsPerfect (standardSU F K hquad (OrdinaryUniformTorusLabelR6.rank k a)) :=
          (hClassical F K hquad (OrdinaryUniformTorusLabelR6.rank k a) (by omega) (by intro he; exact hq3 (hrank.trans he))).1
        letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (OrdinaryUniformTorusLabelR6.rank k a)) :=
          (hClassical F K hquad (OrdinaryUniformTorusLabelR6.rank k a) (by omega) (by intro he; exact hq3 (hrank.trans he))).2
        ∀ (hOmega : BrauerRealisationInput (cover theta))
          (hLower : BrauerRealisationInput (coverLower theta (OrdinaryUniformSelectorCoordinatesR6.unitaryUpper F K hquad k a) (OrdinaryUniformSelectorCoordinatesR6.unitaryEta F K hquad k a p)))
          (chi : Irr (standardSU F K hquad n)),
          Irr.LiesAbove (toGU F K hquad n) chi
            (U.character n hn lam) →
          ∃ (U : Subgroup (standardSU F K hquad n)) (eta0 : Irr U)
            (hselect : characterInnerProduct (eta0 : U → ℂ)
              (chi.realization.representation.character ∘ U.subtype)=1),
            let M := originalLower U eta0
            let beta0 := SourceSelectorCoverR2.beta chi.realization.representation U eta0 hselect
            eta0.field=cyclotomicField p ∧
            Subgroup.center (standardSU F K hquad n)≤M ∧ M<⊤ ∧
            beta0.field=cyclotomicField r ⊔ cyclotomicField p ∧
            (∀ z : Subgroup.center (standardSU F K hquad n),
              beta0 (centerInclusion U eta0 z)/beta0 1=chi z.val/chi 1) ∧
            ∃ P : CyclotomicMatchedPairRealization (standardSU F K hquad n)
                chi.realization (automorphisms chi),
              ∃ E : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
                (∀ m, P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
                (∀ m, P.pair.alpha.character (E m)=beta0 m) ∧
                P.pair.alpha.field=chi.field ⊔ cyclotomicField p ∧
                P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p ∧
                (p=2 → chi.field=cyclotomicField r ∧ P.pair.alpha.field=cyclotomicField r)))) ∨
    (∃hstairs : ∀o,∃a,lam.val o=StaircaseYoungDiagramsR2.staircase a,
    ∃hnot : ¬∃c : Lˣ,c∈WeightedScalarStabilizerR6.support (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∧
      ∀x∈WeightedScalarStabilizerR6.support (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam),c⁻¹*x∈WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam),
    (
    let weights := ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam
    let fibers := SourceUnitaryCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam
    let datum := SourceUnitaryConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers
    let parameter := SourceUnitaryOrbitSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn
    let upperEquiv := SourceUnitaryConcretePrimalR7.standardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang K hquad iK
    let lowerEquiv := SourceUnitaryConcretePrimalR7.lowerStandardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang K hquad iK
    let lowerGroup := rationalM F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK weights
    let inclusionSquare := SourceUnitaryConcretePrimalR7.lower_inclusion F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang K hquad iK
    let fieldStep := f/Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi)
    let regularExtension := StandardUnitaryRegularExtensionR8.Extension F K hquad n p
    let regularAction := StandardUnitaryRegularExtensionR8.action F K hquad n p
    SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)∉StandardUnitaryStabilizerImageR7.image F K hquad n chi ∧
    SourceUnitaryRationalOrbitSubgroupR6.subgroupL F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK<⊤ ∧
    (FullProjectiveCentralizerR6.fullCentralizer K (Fin n) (SourceUnitaryLangDescentR6.sourcePoint F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK).val).comap (CenteredStandardUnitaryGroupR3.standardGU F K hquad n).subtype≤SourceUnitaryRationalOrbitSubgroupR6.subgroupL F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK ∧
    lowerGroup<⊤ ∧
    ∃b : Bool,∃c : fixedTorus (inverseFrobenius F L) 1,∃hc : ∀x,weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p fieldStep) x)=weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x,
    let a := SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b fieldStep c hc hLang K hquad iK f
    let t := SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b fieldStep c hc hLang K hquad iK f
    let B0 := SourceUnitaryRegularWordCoverR8.B0 F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK weights p a t
    let lact := SourceUnitaryOrbitRegularCovarianceR8.lowerHom F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f hq psi V hCovariance hConjugacy hEquivariance b b fieldStep fieldStep c c hc hc
    ∃beta : Irr lowerGroup,
    (pullbackIrr lowerEquiv beta∈series p psi V datum true parameter ∧
      (∀g,chi (upperEquiv g)=(sign p psi V datum*V.induction datum (pullbackIrr lowerEquiv beta).closureValue g : ℂ)) ∧
      chi.field≤beta.field ∧
      (∀gamma : Irr lowerGroup,pullbackIrr lowerEquiv gamma∈series p psi V datum true parameter →
        (∀g,chi (upperEquiv g)=(sign p psi V datum*V.induction datum (pullbackIrr lowerEquiv gamma).closureValue g : ℂ)) →gamma=beta) ∧
      (∀(g : standardSU F K hquad n)(hg : ClassicalSpecialNormalizerR7.specialNormalizes F L datum ((upperEquiv).symm g)),
        Irr.automorphism (ClassicalDLOriginalNormalizerActionR7.action F L datum (standardSU F K hquad n) lowerGroup upperEquiv lowerEquiv inclusionSquare g hg) beta=beta ↔g∈lowerGroup) ∧
      (∀x : B0,Irr.automorphism (regularAction x.val) chi=chi ↔Irr.automorphism (lact x) beta=beta) ∧
      RegularExtensionCharacterStabilizersR8.betaStabilizer regularExtension lowerGroup B0 lact beta=
        SourceUnitaryRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK weights p chi a t ∧
      SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi a t=
        (StandardUnitaryRegularExtensionR8.special F K hquad n p).range⊔
          RegularExtensionCharacterStabilizersR8.betaStabilizer regularExtension lowerGroup B0 lact beta) ∧
    (SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi a t).map regularAction=SelectorStabilizerGeometryR2.automorphisms chi ∧
    (SourceUnitaryRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK weights p chi a t).comap (StandardUnitaryRegularExtensionR8.special F K hquad n p)=lowerGroup ∧
    StandardUnitaryRegularExtensionR8.scalars F K hquad n p≤SourceUnitaryRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK weights p chi a t ∧
    Subgroup.centralizer ((StandardUnitaryRegularExtensionR8.special F K hquad n p).range : Set regularExtension)⊓(SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi a t)=StandardUnitaryRegularExtensionR8.scalars F K hquad n p) ∨ (
    ∃g : CenteredStandardUnitaryGroupR3.standardGU F K hquad n,∃hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) chi=chi,
    ∃z : fixedTorus (inverseFrobenius F L) 1,
      (∀x,ScalarLabelPointExtensionR6.pointLabel L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (z.val*x⁻¹)=ScalarLabelPointExtensionR6.pointLabel L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x) ∧
    ∃hgraph : ∀x,weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x,
    ∃a0 : Lˣ,a0∈WeightedScalarStabilizerR6.support (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∧
      a0⁻¹*(z.val*a0⁻¹)∉WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∧
    SourceUnitaryRationalGraphSubgroupR6.subgroupL F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK z hgraph<⊤ ∧
    (FullProjectiveCentralizerR6.fullCentralizer K (Fin n) (SourceUnitaryLangDescentR6.sourcePoint F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK).val).comap (CenteredStandardUnitaryGroupR3.standardGU F K hquad n).subtype≤SourceUnitaryRationalGraphSubgroupR6.subgroupL F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK z hgraph ∧
    let weights := ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph
    let fibers := SourceUnitaryCentralizerLangR7.graph_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph
    let datum := SourceUnitaryConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers
    let parameter := SourceUnitarySimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam z hgraph hn
    let upperEquiv := SourceUnitaryConcretePrimalR7.standardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang K hquad iK
    let lowerEquiv := SourceUnitaryConcretePrimalR7.lowerStandardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang K hquad iK
    let lowerGroup := rationalM F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK weights
    let inclusionSquare := SourceUnitaryConcretePrimalR7.lower_inclusion F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang K hquad iK
    let graphClass := (StandardUnitaryStabilizerImageR7.pure_graph_mem_iff F K hquad n hKL hn3 chi).mpr ⟨g,hfix⟩
    let fieldStep := f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi graphClass)
    let regularExtension := StandardUnitaryRegularExtensionR8.Extension F K hquad n p
    let regularAction := StandardUnitaryRegularExtensionR8.action F K hquad n p
    lowerGroup<⊤ ∧
    ∃c1 : fixedTorus (inverseFrobenius F L) 1,∃hc1 : ∀x,weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p fieldStep) x)=weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x,
    ∃c2 : fixedTorus (inverseFrobenius F L) 1,∃hc2 : ∀x,weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x,
    let a := SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false fieldStep c1 hc1 hLang K hquad iK f
    let t := SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 c2 hc2 hLang K hquad iK f
    let B0 := SourceUnitaryRegularWordCoverR8.B0 F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK weights p a t
    let lact := SourceUnitaryMixedRegularCovarianceR8.lowerHom F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f hq z hgraph psi V hCovariance hConjugacy hEquivariance false true fieldStep 0 c1 c2 hc1 hc2
    ∃beta : Irr lowerGroup,
    (pullbackIrr lowerEquiv beta∈series p psi V datum true parameter ∧
      (∀g,chi (upperEquiv g)=(sign p psi V datum*V.induction datum (pullbackIrr lowerEquiv beta).closureValue g : ℂ)) ∧
      chi.field≤beta.field ∧
      (∀gamma : Irr lowerGroup,pullbackIrr lowerEquiv gamma∈series p psi V datum true parameter →
        (∀g,chi (upperEquiv g)=(sign p psi V datum*V.induction datum (pullbackIrr lowerEquiv gamma).closureValue g : ℂ)) →gamma=beta) ∧
      (∀(g : standardSU F K hquad n)(hg : ClassicalSpecialNormalizerR7.specialNormalizes F L datum ((upperEquiv).symm g)),
        Irr.automorphism (ClassicalDLOriginalNormalizerActionR7.action F L datum (standardSU F K hquad n) lowerGroup upperEquiv lowerEquiv inclusionSquare g hg) beta=beta ↔g∈lowerGroup) ∧
      (∀x : B0,Irr.automorphism (regularAction x.val) chi=chi ↔Irr.automorphism (lact x) beta=beta) ∧
      RegularExtensionCharacterStabilizersR8.betaStabilizer regularExtension lowerGroup B0 lact beta=
        SourceUnitaryRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK weights p chi a t ∧
      SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi a t=
        (StandardUnitaryRegularExtensionR8.special F K hquad n p).range⊔
          RegularExtensionCharacterStabilizersR8.betaStabilizer regularExtension lowerGroup B0 lact beta) ∧
    (SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi a t).map regularAction=SelectorStabilizerGeometryR2.automorphisms chi ∧
    (SourceUnitaryRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK weights p chi a t).comap (StandardUnitaryRegularExtensionR8.special F K hquad n p)=lowerGroup ∧
    StandardUnitaryRegularExtensionR8.scalars F K hquad n p≤SourceUnitaryRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK weights p chi a t ∧
    Subgroup.centralizer ((StandardUnitaryRegularExtensionR8.special F K hquad n p).range : Set regularExtension)⊓(SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi a t)=StandardUnitaryRegularExtensionR8.scalars F K hquad n p) ∨ (
    ∃c0 : Lˣ,∃a0 b0 : ℕ,∃hb0 : 0<b0,∃hba : b0<a0,
      ScalarLabelPointExtensionR6.pointLabel L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam=FiniteSourceTwoColourTorusR6.scalarColour
        (Nat.card (WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))) c0 a0 b0 ∧
      OrdinaryUniformRootCosetR6.Stable (inverseFrobenius F L)
        (Nat.card (WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))) c0 ∧
      n=Nat.card (WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))*(a0*(a0+1)/2+b0*(b0+1)/2) ∧
    ∃ (k : ℕ) (hkpos : 0<k),
      letI : NeZero k := ⟨hkpos.ne'⟩
      ∃ (horder : k=Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam)))
        (c0 : Lˣ) (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a)
        (h2kp : (2*k).Coprime p)
        (hstable : Stable (inverseFrobenius F L) k c0) (hrank : n=FiniteSourceTwoColourTorusR6.rank k a b) (t : ℤ),
        Odd (Nat.card F) ∧ 0≤t ∧ t<(k:ℤ) ∧
        (psi c0).val^(-(Nat.card F:ℤ)-1)=ScalarRootJoinCongruenceR3.primitiveUnit k^t ∧
        let rho0 := unitaryRho h hb hJordan hGU F K L hquad iK (FiniteSourceTwoColourTorusR6.rank k a b) (FiniteSourceTwoColourTorusR6.rank_pos ha hbpos) p psi
          (SourcePacketTwoColourR6.unitaryScalarLabel F L p psi k h2kp c0 a b ha hbpos hstable)
        let total := SourceUnequalUnitaryMultiplicityR6.total_multiplicity_one
          h hb ht hs hdual homega hmon hJordan hGUunip hKostka F K L hquad iK p psi k h2kp c0 a b ha hbpos hab hstable hGU
        let theta := OrdinarySelectedCharacterR6.selected (toGU F K hquad (FiniteSourceTwoColourTorusR6.rank k a b))
          (Subgroup.subtype (OrdinaryUnequalSelectorCoordinatesR6.unitaryUpper F K hquad k a b hab)) rho0 (OrdinaryUnequalSelectorCoordinatesR6.unitaryEta F K hquad k a b hab p) total
        let r := Nat.gcd k (Nat.card F+1) / Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs
        letI : Group.IsPerfect (standardSU F K hquad (FiniteSourceTwoColourTorusR6.rank k a b)) :=
          (hClassical F K hquad (FiniteSourceTwoColourTorusR6.rank k a b) (by omega) (by intro he; have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four hkpos hbpos hab; omega)).1
        letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (FiniteSourceTwoColourTorusR6.rank k a b)) :=
          (hClassical F K hquad (FiniteSourceTwoColourTorusR6.rank k a b) (by omega) (by intro he; have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four hkpos hbpos hab; omega)).2
        ∀ (hOmega : BrauerRealisationInput (cover theta))
          (hLower : BrauerRealisationInput (coverLower theta (OrdinaryUnequalSelectorCoordinatesR6.unitaryUpper F K hquad k a b hab) (OrdinaryUnequalSelectorCoordinatesR6.unitaryEta F K hquad k a b hab p)))
          (chi : Irr (standardSU F K hquad n)),
          Irr.LiesAbove (toGU F K hquad n) chi
            (U.character n hn lam) →
          ∃ (U : Subgroup (standardSU F K hquad n)) (eta0 : Irr U)
            (hselect : characterInnerProduct (eta0 : U → ℂ)
              (chi.realization.representation.character ∘ U.subtype)=1),
            let M := originalLower U eta0
            let beta0 := SourceSelectorCoverR2.beta chi.realization.representation U eta0 hselect
            eta0.field=cyclotomicField p ∧
            Subgroup.center (standardSU F K hquad n)≤M ∧ M<⊤ ∧
            beta0.field=cyclotomicField r ⊔ cyclotomicField p ∧
            (∀ z : Subgroup.center (standardSU F K hquad n),
              beta0 (centerInclusion U eta0 z)/beta0 1=chi z.val/chi 1) ∧
            ∃ P : CyclotomicMatchedPairRealization (standardSU F K hquad n)
                chi.realization (automorphisms chi),
              ∃ E : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
                (∀ m, P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
                (∀ m, P.pair.alpha.character (E m)=beta0 m) ∧
                P.pair.alpha.field=chi.field ⊔ cyclotomicField p ∧
                P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p))) := by
  letI : Group.IsPerfect (standardSU F K hquad n) := (hClassical F K hquad n hn3 hq3).1
  letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n) := (hClassical F K hquad n hn3 hq3).2
  set_option backward.isDefEq.respectTransparency true in
    have hparam := SourceOriginalSeriesParametrizationR8.unitary_all_constituents h hb hJordan F L K hquad iK hGrove p psi U hE2 hGU hEx n hn V hEval hColumn hConjugacy hLang hCycles hOddCycles chi
  obtain ⟨lam,hAbove,hseries⟩ := hparam
  have hOrbit : fullAlgebraicCentralizerContained F L (SourceUnitaryConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) (SourceUnitaryCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam)) (SourceUnitaryOrbitSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn) := SourceUnitaryOrbitSimultaneousDualR7.lower_full_algebraic F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn
  have hGraph : ∀(z : fixedTorus (inverseFrobenius F L) 1)(hgraph : ∀x,weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x),fullAlgebraicCentralizerContained F L (SourceUnitaryConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph) (SourceUnitaryCentralizerLangR7.graph_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph)) (SourceUnitarySimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam z hgraph hn) := by
    intro z hgraph
    exact SourceUnitarySimultaneousDualR7.lower_full_algebraic F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam z hgraph hn
  refine ⟨lam,hAbove,hseries,hOrbit,hGraph,?_⟩
  by_cases hstairs : ∀o,∃a,lam.val o=StaircaseYoungDiagramsR2.staircase a
  · by_cases horbit : ∃c : Lˣ,c∈WeightedScalarStabilizerR6.support (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∧
        ∀x∈WeightedScalarStabilizerR6.support (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam),c⁻¹*x∈WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam)
    · obtain ⟨c,hc,horbit⟩ := horbit
      refine Or.inr (Or.inl ⟨hstairs,c,hc,horbit,?_⟩)
      by_cases hk1 : Nat.card (WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))=1
      · refine Or.inl ⟨hk1,?_⟩
        exact SourceUnitaryPublishedSingletonConclusionR6.published_singleton_conclusion
          (h:=h) (hb:=hb) (hJordan:=hJordan) (hGU:=hGU) (hres:=hres) (ht:=ht) (F:=F) (L:=L) (p:=p) (psi:=psi) (U:=U) (hE2:=hE2) (n:=n) (hKL:=hKL) (hClassical:=hClassical) (hUnip:=hGUunip) (hm:=hKostka) (hn:=hn3) (lam:=lam) (rho:=(U.character n hn lam)) (hrho:=rfl) (hstairs:=hstairs) (c:=c) (hc:=hc) (horbit:=horbit) (hkcard:=hk1) (K:=K) (hquad:=hquad) (e:=iK) (hGrove:=hGrove) (hq:=hq3)
      · have hkpos := ScalarLabelWeightedSupportR6.stabilizer_order_pos L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam hn
        have hk2 : 2≤Nat.card (WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam)) := by omega
        refine Or.inr ⟨hk2,?_⟩
        exact SourceUnitaryPublishedUniformConclusionR6.published_uniform_conclusion
          (h:=h) (hb:=hb) (ht:=ht) (hs:=hs) (hdual:=hdual) (homega:=homega) (hmon:=hmon) (hJordan:=hJordan) (hGU:=hGU) (hGUunip:=hGUunip) (hKostka:=hKostka) (hsep:=hsep) (F:=F) (L:=L) (p:=p) (psi:=psi) (U:=U) (hE2:=hE2) (n:=n) (hKL:=hKL) (hClassical:=hClassical) (input:=input) (hn:=hn3) (lam:=lam) (rho:=(U.character n hn lam)) (hrho:=rfl) (hstairs:=hstairs) (c:=c) (hc:=hc) (horbit:=horbit) (hkcard:=hk2) (hSU:=hSU) (K:=K) (hquad:=hquad) (e:=iK) (hGrove:=hGrove) (hq:=hq3)
    · have hnot := horbit
      refine Or.inr (Or.inr ⟨hstairs,hnot,?_⟩)
      exact SourcePublishedStaircaseResidualConclusionsR8.Unitary.alternatives
          (h:=h) (hb:=hb) (ht:=ht) (hs:=hs) (hdual:=hdual) (homega:=homega) (hmon:=hmon) (hJordan:=hJordan) (hGU:=hGU) (hGUunip:=hGUunip) (hKostka:=hKostka) (hsep:=hsep) (F:=F) (L:=L) (p:=p) (n:=n) (hn:=hn) (hLang:=hLang) (hCycles:=hCycles) (psi:=psi) (V:=V) (U:=U) (hE2:=hE2) (hEval:=hEval) (hColumn:=hColumn) (hNat:=hNat) (hSigned:=hSigned) (hGalois:=hGalois) (hCovariance:=hCovariance) (hPartition:=hPartition) (hConjugacy:=hConjugacy) (hEquivariance:=hEquivariance) (hNormalizer:=hNormalizer) (hLift:=hLift) (hAmbient:=hAmbient) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (hClassical:=hClassical) (input:=input) (lam:=lam) (rho:=(U.character n hn lam)) (hrho:=rfl) (hchi:=hAbove) (hstairs:=hstairs) (hnot:=hnot) (hSU:=hSU) (K:=K) (hquad:=hquad) (iK:=iK) (hGrove:=hGrove) (hOddCycles:=hOddCycles)
  · have hnonSource : ∃o,∀a,lam.val o≠StaircaseYoungDiagramsR2.staircase a := by
      simpa only [not_forall,not_exists] using hstairs
    refine Or.inl ⟨hnonSource,?_⟩
    exact SourceUnitaryNonstaircaseConclusionR6.source_nonstaircase_conclusion
          (h:=h) (hb:=hb) (ht:=ht) (hJordan:=hJordan) (hGU:=hGU) (F:=F) (L:=L) (p:=p) (psi:=psi) (U:=U) (hE2:=hE2) (n:=n) (chi:=chi) (hKL:=hKL) (hClassical:=hClassical) (hn:=hn3) (K:=K) (hquad:=hquad) (e:=iK) (hGrove:=hGrove) (hq:=hq3) (hGL:=hGL) (hsepGL:=hsepGL) (hsepGU:=hsep) (hpieri:=hpieri) (hmn:=hmn) (hPure:=hPure) (hMixed:=hMixed) (alpha:=lam) (hnonSource:=hnonSource) (originalRho:=(U.character n hn lam)) (hrho:=rfl) (hchiSource:=hAbove)

end Feit.SourceOriginalTypeACaseConclusionsR8.Unitary
