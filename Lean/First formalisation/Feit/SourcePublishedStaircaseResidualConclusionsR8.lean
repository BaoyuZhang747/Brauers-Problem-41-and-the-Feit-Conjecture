import Feit.SourceLinearPublishedOrbitRegularConclusionR8
import Feit.SourceUnitaryPublishedOrbitRegularConclusionR8
import Feit.SourcePublishedMovedGraphRegularConclusionsR8
import Feit.SourcePublishedUnequalProfileConclusionsR8
import Feit.SourceLinearOuterCaseAlternativesR7
import Feit.SourceUnitaryOuterCaseAlternativesR7

/- Actual original staircase/non-one-orbit alternatives. The same original
label and constituent determine every branch. In the first two branches the
same proper finite rational subgroup and beta retain the entire derived
regular-extension conclusion. The third branch retains the literal unequal
profile and its published matched-cover/field/central-character conclusion.
No desired branch conclusion, series membership, or character comparison is
an input. Geometric Levi recognition and final regular-branch matched/skew
conclusions remain separate. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

namespace Feit.SourcePublishedStaircaseResidualConclusionsR8.Linear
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
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (n : ℕ)
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n)) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n) (hn : 0<n)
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
  (rho : Irr (GeneralLinearGroup (Fin n) F)) (hrho : rho=U.character n hn lam)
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
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
variable (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin n) F))
  (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)
  (input : ComplementConjugacyInputR3.PublishedInput)
include hE2 hrho hEval hColumn hNat hCycles hclosed hp hchar hPerfect hSimple hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hn3 hq hGL hGLunip hKostka hsep hSL hClassical input in
theorem alternatives (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)
    (hstairs : ∀o,∃a,lam.val o=StaircaseYoungDiagramsR2.staircase a)
    (hnot : ¬∃c : Lˣ,c∈WeightedScalarStabilizerR6.support (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∧
      ∀x∈WeightedScalarStabilizerR6.support (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam),
        c⁻¹*x∈WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam)) :
    (
    let weights := ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam
    let fibers := SourceLinearCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam
    let datum := SourceLinearConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers
    let parameter := SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn
    let upperEquiv := standardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang 
    let lowerEquiv := lowerStandardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang 
    let lowerGroup := rationalM F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang  weights
    let inclusionSquare := lower_inclusion F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang 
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
    let upperEquiv := standardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang 
    let lowerEquiv := lowerStandardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang 
    let lowerGroup := rationalM F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang  weights
    let inclusionSquare := lower_inclusion F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang 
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
        (hstable : Stable (scalarFrobenius F L) k c0) (hrank : n=rank k a b) (t : ℤ),
        Odd (Nat.card F) ∧ 0≤t ∧ t<(k:ℤ) ∧
        (psi c0).val^((Nat.card F:ℤ)-1)=ScalarRootJoinCongruenceR3.primitiveUnit k^t ∧
        let rho0 := linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbpos) p psi
          (linearScalarLabel F L p psi k h2kp c0 a b ha hbpos hstable)
        let total := SourceUnequalLinearMultiplicityOneR6.total_eta_multiplicity_one
          h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka F L p psi k h2kp c0 a b ha hbpos hab hstable
        let theta := OrdinarySelectedCharacterR6.selected Matrix.SpecialLinearGroup.toGL
          (Subgroup.subtype (linearUpper F k a b hab)) rho0 (linearEta F k a b hab p) total
        let r := Nat.gcd k (Nat.card F-1) / Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs
        letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) :=
          (hClassical F (rank k a b) (by omega)).1
        letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a b))) :=
          (hClassical F (rank k a b) (by omega)).2
        ∀ (hOmega : BrauerRealisationInput (cover theta))
          (hLower : BrauerRealisationInput (coverLower theta (linearUpper F k a b hab) (linearEta F k a b hab p)))
          (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)),
          Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
            rho →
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
                P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p) := by
  rcases SourceLinearOuterCaseAlternativesR7.alternatives h hb hJordan hGL hsep F L p psi U hE2 n hn lam rho hrho chi hchi hKL hn3 hLang hstairs hnot with ho | hm | hu
  · obtain ⟨hno,hL,hM,hcentral⟩ := ho
    refine Or.inl ⟨hno,hL,hcentral,hM,?_⟩
    exact SourceLinearPublishedOrbitRegularConclusionR8.exists_extension
      (h:=h) (hb:=hb) (hJordan:=hJordan) (F:=F) (L:=L) (p:=p) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (hCycles:=hCycles) (psi:=psi) (V:=V) (U:=U) (hE2:=hE2) (rho:=rho) (hrho:=hrho) (hEval:=hEval) (hColumn:=hColumn) (hNat:=hNat) (hSigned:=hSigned) (hGalois:=hGalois) (hCovariance:=hCovariance) (hPartition:=hPartition) (hConjugacy:=hConjugacy) (hEquivariance:=hEquivariance) (hNormalizer:=hNormalizer) (hLift:=hLift) (hAmbient:=hAmbient) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (hno:=hno) (hchi:=hchi)
  · obtain ⟨g,hfix,z,hpoints,hgraph,a0,ha0,hne,hL,hM,hcentral⟩ := hm
    refine Or.inr (Or.inl ⟨g,hfix,z,hpoints,hgraph,a0,ha0,hne,hL,hcentral,?_⟩)
    exact SourcePublishedMovedGraphRegularConclusionsR8.Linear.exists_proper_extension
      (h:=h) (hb:=hb) (hJordan:=hJordan) (F:=F) (L:=L) (p:=p) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (hCycles:=hCycles) (psi:=psi) (V:=V) (U:=U) (hE2:=hE2) (rho:=rho) (hrho:=hrho) (hEval:=hEval) (hColumn:=hColumn) (hNat:=hNat) (hSigned:=hSigned) (hGalois:=hGalois) (hCovariance:=hCovariance) (hPartition:=hPartition) (hConjugacy:=hConjugacy) (hEquivariance:=hEquivariance) (hNormalizer:=hNormalizer) (hLift:=hLift) (hAmbient:=hAmbient) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (z:=z) (hgraph:=hgraph) (g:=g) (hfix:=hfix) (a0:=a0) (ha0:=ha0) (hne:=hne) (hchi:=hchi)
  · obtain ⟨c0,a0,b0,hb0,hba,hprofile,hstable,hrank⟩ := hu
    refine Or.inr (Or.inr ⟨c0,a0,b0,hb0,hba,hprofile,hstable,hrank,?_⟩)
    exact SourcePublishedUnequalProfileConclusionsR8.Linear.unequal_profile_conclusion
      (h:=h) (hb:=hb) (ht:=ht) (hs:=hs) (hdual:=hdual) (homega:=homega) (hmon:=hmon) (hJordan:=hJordan) (hGL:=hGL) (hGLunip:=hGLunip) (hKostka:=hKostka) (hsep:=hsep) (F:=F) (L:=L) (p:=p) (psi:=psi) (U:=U) (hE2:=hE2) (n:=n) (lam:=lam) (rho:=rho) (hrho:=hrho) (c0:=c0) (a0:=a0) (b0:=b0) (hb0:=hb0) (hba:=hba) (hClassical:=hClassical) (input:=input) (hSL:=hSL) (hn:=hn3) (hKL:=hKL) (hprofile:=hprofile) (hnot:=hnot)

end Feit.SourcePublishedStaircaseResidualConclusionsR8.Linear

namespace Feit.SourcePublishedStaircaseResidualConclusionsR8.Unitary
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
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (n : ℕ)
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n)) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n) (hn : 0<n)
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
  (rho : Irr (CenteredStandardUnitaryGroupR3.standardGU F K hquad n)) (hrho : rho=U.character n hn lam)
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
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (standardSU F K hquad n))
local instance finiteSU : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hSU : BrauerRealisationInput (standardSU F K hquad n))
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)
  (input : ComplementConjugacyInputR3.PublishedInput)
include hE2 hrho hEval hColumn hNat hCycles hOddCycles hclosed hp hchar hPerfect hSimple hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hn3 hq hGU hGUunip hKostka hsep hSU hClassical input in
theorem alternatives (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)
    (hstairs : ∀o,∃a,lam.val o=StaircaseYoungDiagramsR2.staircase a)
    (hnot : ¬∃c : Lˣ,c∈WeightedScalarStabilizerR6.support (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam) ∧
      ∀x∈WeightedScalarStabilizerR6.support (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam),
        c⁻¹*x∈WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam)) :
    (
    let weights := ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam
    let fibers := SourceUnitaryCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam
    let datum := SourceUnitaryConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers
    let parameter := SourceUnitaryOrbitSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn
    let upperEquiv := standardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang K hquad iK
    let lowerEquiv := lowerStandardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang K hquad iK
    let lowerGroup := rationalM F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK weights
    let inclusionSquare := lower_inclusion F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang K hquad iK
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
    let upperEquiv := standardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang K hquad iK
    let lowerEquiv := lowerStandardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang K hquad iK
    let lowerGroup := rationalM F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK weights
    let inclusionSquare := lower_inclusion F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn weights fibers hLang K hquad iK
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
        (hstable : Stable (inverseFrobenius F L) k c0) (hrank : n=rank k a b) (t : ℤ),
        Odd (Nat.card F) ∧ 0≤t ∧ t<(k:ℤ) ∧
        (psi c0).val^(-(Nat.card F:ℤ)-1)=ScalarRootJoinCongruenceR3.primitiveUnit k^t ∧
        let rho0 := unitaryRho h hb hJordan hGU F K L hquad iK (rank k a b) (rank_pos ha hbpos) p psi
          (unitaryScalarLabel F L p psi k h2kp c0 a b ha hbpos hstable)
        let total := SourceUnequalUnitaryMultiplicityR6.total_multiplicity_one
          h hb ht hs hdual homega hmon hJordan hGUunip hKostka F K L hquad iK p psi k h2kp c0 a b ha hbpos hab hstable hGU
        let theta := OrdinarySelectedCharacterR6.selected (toGU F K hquad (rank k a b))
          (Subgroup.subtype (unitaryUpper F K hquad k a b hab)) rho0 (unitaryEta F K hquad k a b hab p) total
        let r := Nat.gcd k (Nat.card F+1) / Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs
        letI : Group.IsPerfect (standardSU F K hquad (rank k a b)) :=
          (hClassical F K hquad (rank k a b) (by omega) (by intro he; have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four hkpos hbpos hab; omega)).1
        letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a b)) :=
          (hClassical F K hquad (rank k a b) (by omega) (by intro he; have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four hkpos hbpos hab; omega)).2
        ∀ (hOmega : BrauerRealisationInput (cover theta))
          (hLower : BrauerRealisationInput (coverLower theta (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p)))
          (chi : Irr (standardSU F K hquad n)),
          Irr.LiesAbove (toGU F K hquad n) chi
            rho →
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
                P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p) := by
  rcases SourceUnitaryOuterCaseAlternativesR7.alternatives h hb hJordan hGU hsep F K L hquad iK hGrove p psi U hE2 n hn lam rho hrho chi hchi hKL hn3 hLang hstairs hnot with ho | hm | hu
  · obtain ⟨hno,hL,hM,hcentral⟩ := ho
    refine Or.inl ⟨hno,hL,hcentral,hM,?_⟩
    exact SourceUnitaryPublishedOrbitRegularConclusionR8.exists_extension
      (h:=h) (hb:=hb) (hJordan:=hJordan) (F:=F) (L:=L) (p:=p) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (hCycles:=hCycles) (psi:=psi) (V:=V) (U:=U) (hE2:=hE2) (rho:=rho) (hrho:=hrho) (hEval:=hEval) (hColumn:=hColumn) (hNat:=hNat) (hSigned:=hSigned) (hGalois:=hGalois) (hCovariance:=hCovariance) (hPartition:=hPartition) (hConjugacy:=hConjugacy) (hEquivariance:=hEquivariance) (hNormalizer:=hNormalizer) (hLift:=hLift) (hAmbient:=hAmbient) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (K:=K) (hquad:=hquad) (iK:=iK) (hGrove:=hGrove) (hOddCycles:=hOddCycles) (hno:=hno) (hchi:=hchi)
  · obtain ⟨g,hfix,z,hpoints,hgraph,a0,ha0,hne,hL,hM,hcentral⟩ := hm
    refine Or.inr (Or.inl ⟨g,hfix,z,hpoints,hgraph,a0,ha0,hne,hL,hcentral,?_⟩)
    exact SourcePublishedMovedGraphRegularConclusionsR8.Unitary.exists_proper_extension
      (h:=h) (hb:=hb) (hJordan:=hJordan) (F:=F) (L:=L) (p:=p) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (hCycles:=hCycles) (psi:=psi) (V:=V) (U:=U) (hE2:=hE2) (rho:=rho) (hrho:=hrho) (hEval:=hEval) (hColumn:=hColumn) (hNat:=hNat) (hSigned:=hSigned) (hGalois:=hGalois) (hCovariance:=hCovariance) (hPartition:=hPartition) (hConjugacy:=hConjugacy) (hEquivariance:=hEquivariance) (hNormalizer:=hNormalizer) (hLift:=hLift) (hAmbient:=hAmbient) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (K:=K) (hquad:=hquad) (iK:=iK) (hGrove:=hGrove) (hOddCycles:=hOddCycles) (z:=z) (hgraph:=hgraph) (g:=g) (hfix:=hfix) (a0:=a0) (ha0:=ha0) (hne:=hne) (hchi:=hchi)
  · obtain ⟨c0,a0,b0,hb0,hba,hprofile,hstable,hrank⟩ := hu
    refine Or.inr (Or.inr ⟨c0,a0,b0,hb0,hba,hprofile,hstable,hrank,?_⟩)
    exact SourcePublishedUnequalProfileConclusionsR8.Unitary.unequal_profile_conclusion
      (h:=h) (hb:=hb) (ht:=ht) (hs:=hs) (hdual:=hdual) (homega:=homega) (hmon:=hmon) (hJordan:=hJordan) (hGU:=hGU) (hGUunip:=hGUunip) (hKostka:=hKostka) (hsep:=hsep) (F:=F) (L:=L) (p:=p) (psi:=psi) (U:=U) (hE2:=hE2) (n:=n) (lam:=lam) (rho:=rho) (hrho:=hrho) (c0:=c0) (a0:=a0) (b0:=b0) (hb0:=hb0) (hba:=hba) (hClassical:=hClassical) (input:=input) (hSU:=hSU) (K:=K) (hquad:=hquad) (hGrove:=hGrove) (hn:=hn3) (hKL:=hKL) (hprofile:=hprofile) (hnot:=hnot) (e:=iK)

end Feit.SourcePublishedStaircaseResidualConclusionsR8.Unitary
