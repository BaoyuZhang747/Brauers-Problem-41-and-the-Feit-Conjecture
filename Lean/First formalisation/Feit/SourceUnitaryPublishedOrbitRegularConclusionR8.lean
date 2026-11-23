/- Conditional use of the exact toral-column naturality registered at
outputs/formalisation/resume8-concrete-toral-naturality-input-registration.json,
SHA256 5b9a7b3e4943a4b0edb668cda0e7c5f7dde54b11f01ab7d0922e060c5b7ed3c4.
The original published rho and its constituent derive the exact block-series
premise internally. SAME e, Grove, subgroup and beta clauses are retained. -/
import Feit.SourceOriginalProperLeviSeriesR8
import Feit.SourceUnitaryOrbitRegularConclusionR8
import Feit.InductionConstituents

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceUnitaryPublishedOrbitRegularConclusionR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryConcretePrimalR7 SourceUnitaryRationalSpecialActionsR6
open SourceUnitaryRationalSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open VirtualFiberProduct
open CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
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
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam
local notation "hW" => SourceUnitaryCentralizerLangR7.orbit_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam
local notation "D" => SourceUnitaryConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW
local notation "s" => SourceUnitaryOrbitSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn
local notation "eN" => standardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang K hquad iK
local notation "eM" => lowerStandardEquiv F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang K hquad iK
local notation "M" => rationalM F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W
local notation "incl" => lower_inclusion F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW hLang K hquad iK


variable [Algebra (ZMod p) K]
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (standardSU F K hquad n))
  (hno : SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) ∉StandardUnitaryStabilizerImageR7.image F K hquad n chi)
local notation "k0" => f/Nat.card (StandardUnitaryStabilizerImageR7.image F K hquad n chi)

local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "act" => StandardUnitaryRegularExtensionR8.action F K hquad n p

local instance finiteSU : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hE2 hrho hEval hColumn hNat hCycles hOddCycles hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hPerfect hSimple hn3 hq hno in
theorem exists_extension (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho) :
    ∃b : Bool,∃c : fixedTorus (inverseFrobenius F L) 1,∃hc : ∀x,weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k0) x)=weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x,
    let a := SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b k0 c hc hLang K hquad iK f
    let t := SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn b k0 c hc hLang K hquad iK f
    let B0 := SourceUnitaryRegularWordCoverR8.B0 F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W p a t
    let lact := SourceUnitaryOrbitRegularCovarianceR8.lowerHom F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f hq psi V hCovariance hConjugacy hEquivariance b b k0 k0 c c hc hc
    ∃beta : Irr M,
    (pullbackIrr eM beta∈series p psi V D true s ∧
      (∀g,chi (eN g)=(sign p psi V D*V.induction D (pullbackIrr eM beta).closureValue g : ℂ)) ∧
      chi.field≤beta.field ∧
      (∀gamma : Irr M,pullbackIrr eM gamma∈series p psi V D true s →
        (∀g,chi (eN g)=(sign p psi V D*V.induction D (pullbackIrr eM gamma).closureValue g : ℂ)) →gamma=beta) ∧
      (∀(g : standardSU F K hquad n)(hg : ClassicalSpecialNormalizerR7.specialNormalizes F L D ((eN).symm g)),
        Irr.automorphism (ClassicalDLOriginalNormalizerActionR7.action F L D (standardSU F K hquad n) M eN eM incl g hg) beta=beta ↔g∈M) ∧
      (∀x : B0,Irr.automorphism (act x.val) chi=chi ↔Irr.automorphism (lact x) beta=beta) ∧
      RegularExtensionCharacterStabilizersR8.betaStabilizer Ext M B0 lact beta=
        SourceUnitaryRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W p chi a t ∧
      SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi a t=
        (StandardUnitaryRegularExtensionR8.special F K hquad n p).range⊔
          RegularExtensionCharacterStabilizersR8.betaStabilizer Ext M B0 lact beta) ∧
    (SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi a t).map act=SelectorStabilizerGeometryR2.automorphisms chi ∧
    (SourceUnitaryRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W p chi a t).comap (StandardUnitaryRegularExtensionR8.special F K hquad n p)=M ∧
    StandardUnitaryRegularExtensionR8.scalars F K hquad n p≤SourceUnitaryRegularCharacterCoverR8.B F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W p chi a t ∧
    Subgroup.centralizer ((StandardUnitaryRegularExtensionR8.special F K hquad n p).range : Set Ext)⊓(SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi a t)=StandardUnitaryRegularExtensionR8.scalars F K hquad n p := by
  have hseries := SourceOriginalProperLeviSeriesR8.unitary_orbit h hb hJordan F L K hquad iK hGrove p psi U hE2
    n hn lam rho hrho V hEval hColumn hNat hConjugacy hLang hCycles hOddCycles chi hchi
  exact SourceUnitaryOrbitRegularConclusionR8.exists_extension F L p
    (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK psi V hSigned hGalois hCovariance
    hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hn3 f hq chi hno hseries

end Feit.SourceUnitaryPublishedOrbitRegularConclusionR8
