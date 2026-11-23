/- Conditional use of the exact toral-column naturality registered at
outputs/formalisation/resume8-concrete-toral-naturality-input-registration.json,
SHA256 5b9a7b3e4943a4b0edb668cda0e7c5f7dde54b11f01ab7d0922e060c5b7ed3c4.
The fixed genuinely published V, SAME psi and literal original Lang intertwiner
are retained. No input inhabitant, comparison or series premise is constructed. -/
import Feit.SourceOriginalProperLeviSeriesR8
import Feit.SourceLinearOrbitRegularConclusionR8
import Feit.InductionConstituents

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceLinearPublishedOrbitRegularConclusionR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearConcretePrimalR7 SourceLinearRationalSpecialActionsR6
open SourceLinearRationalWeightSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open VirtualFiberProduct


variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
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
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam
local notation "hW" => SourceLinearCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam
local notation "D" => SourceLinearConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW
local notation "s" => SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn
local notation "eN" => standardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang 
local notation "eM" => lowerStandardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang 
local notation "M" => rationalM F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang  W
local notation "incl" => lower_inclusion F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang 


variable [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hno : StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n)) ∉StandardLinearStabilizerImageR7.image F (Fin n) chi)
local notation "k0" => f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)

local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "act" => StandardLinearRegularExtensionR8.action F n p

include hE2 hrho hEval hColumn hNat hCycles hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hPerfect hSimple hn3 hq hno in
theorem exists_extension (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho) :
    ∃b : Bool,∃c : fixedTorus (scalarFrobenius F L) 1,∃hc : ∀x,weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k0) x)=weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x,
    let a := SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b k0 c hc hLang
    let t := SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b k0 c hc hLang
    let B0 := SourceLinearRegularWordCoverR8.B0 F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang W p a t
    let lact := SourceLinearOrbitRegularCovarianceR8.lowerHom F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang psi V hCovariance hConjugacy hEquivariance b b k0 k0 c c hc hc
    ∃beta : Irr M,
    (pullbackIrr eM beta∈series p psi V D true s ∧
      (∀g,chi (eN g)=(sign p psi V D*V.induction D (pullbackIrr eM beta).closureValue g : ℂ)) ∧
      chi.field≤beta.field ∧
      (∀gamma : Irr M,pullbackIrr eM gamma∈series p psi V D true s →
        (∀g,chi (eN g)=(sign p psi V D*V.induction D (pullbackIrr eM gamma).closureValue g : ℂ)) →gamma=beta) ∧
      (∀(g : SpecialLinearGroup (Fin n) F)(hg : ClassicalSpecialNormalizerR7.specialNormalizes F L D ((eN).symm g)),
        Irr.automorphism (ClassicalDLOriginalNormalizerActionR7.action F L D (SpecialLinearGroup (Fin n) F) M eN eM incl g hg) beta=beta ↔g∈M) ∧
      (∀x : B0,Irr.automorphism (act x.val) chi=chi ↔Irr.automorphism (lact x) beta=beta) ∧
      RegularExtensionCharacterStabilizersR8.betaStabilizer Ext M B0 lact beta=
        SourceLinearRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang W p chi a t ∧
      SourceLinearRegularCharacterCoverR8.A F n p chi a t=
        (StandardLinearRegularExtensionR8.special F n p).range⊔
          RegularExtensionCharacterStabilizersR8.betaStabilizer Ext M B0 lact beta) ∧
    (SourceLinearRegularCharacterCoverR8.A F n p chi a t).map act=SelectorStabilizerGeometryR2.automorphisms chi ∧
    (SourceLinearRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang W p chi a t).comap (StandardLinearRegularExtensionR8.special F n p)=M ∧
    StandardLinearRegularExtensionR8.scalars F n p≤SourceLinearRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang W p chi a t ∧
    Subgroup.centralizer ((StandardLinearRegularExtensionR8.special F n p).range : Set Ext)⊓(SourceLinearRegularCharacterCoverR8.A F n p chi a t)=StandardLinearRegularExtensionR8.scalars F n p := by
  have hseries := SourceOriginalProperLeviSeriesR8.linear_orbit h hb hJordan F L p psi U hE2
    n hn lam rho hrho V hEval hColumn hNat hConjugacy hLang hCycles chi hchi
  exact SourceLinearOrbitRegularConclusionR8.exists_extension F L p
    (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang psi V hSigned hGalois hCovariance
    hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hn3 f hq chi hno hseries

end Feit.SourceLinearPublishedOrbitRegularConclusionR8

