/- Actual original moved corrected-graph branch. The whole corrected word
fixes the original constituent; its outer class is derived to lie in E.
The SAME moved full-scalar orbit proves the actual subgroup M proper.
The registered column/naturality inputs derive the upper-series membership;
the SAME beta and complete regular-extension conclusion are retained.
No geometric Levi recognition or final matched/skew conclusion is asserted. -/
import Feit.SourceOriginalProperLeviSeriesR8
import Feit.SourceLinearMixedRegularConclusionR8
import Feit.SourceUnitaryMixedRegularConclusionR8
import Feit.SourceLinearRationalGraphSubgroupR6
import Feit.SourceUnitaryRationalProperR6
import Feit.InductionConstituents

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Feit.SourcePublishedMovedGraphRegularConclusionsR8.Linear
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

  (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (z.val*x⁻¹)=
    weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x)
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
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph
local notation "hW" => SourceLinearCentralizerLangR7.graph_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph
local notation "D" => SourceLinearConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW
local notation "s" => SourceLinearSimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam z hgraph hn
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
  (g : GeneralLinearGroup (Fin n) F)
  (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*StandardLinearAutomorphismsR3.graph F (Fin n)) chi=chi)
local notation "hgraphE" => (StandardLinearStabilizerImageR7.pure_graph_mem_iff F (Fin n) p hKL (by simpa using hn3) chi).mpr ⟨g,hfix⟩
local notation "k0" => f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa using hn3) chi)

local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "act" => StandardLinearRegularExtensionR8.action F n p

include hE2 hrho hEval hColumn hNat hCycles hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hPerfect hSimple hn3 hq hfix in
theorem exists_proper_extension
    (a0 : Lˣ) (ha0 : weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam a0≠0)
    (hne : a0⁻¹*(z.val*a0⁻¹)∉WeightedScalarStabilizerR6.stabilizer
      (weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))
    (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho) :
    M<⊤ ∧
    ∃c1 : fixedTorus (scalarFrobenius F L) 1,∃hc1 : ∀x,weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k0) x)=weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x,
    ∃c2 : fixedTorus (scalarFrobenius F L) 1,∃hc2 : ∀x,weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x,
    let a := SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false k0 c1 hc1 hLang
    let t := SourceLinearRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 c2 hc2 hLang
    let B0 := SourceLinearRegularWordCoverR8.B0 F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang W p a t
    let lact := SourceLinearMixedRegularCovarianceR8.lowerHom F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang z hgraph psi V hCovariance hConjugacy hEquivariance false true k0 0 c1 c2 hc1 hc2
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
  have hseries := SourceOriginalProperLeviSeriesR8.linear_mixed h hb hJordan F L p psi U hE2
    n hn lam rho hrho V hEval hColumn hNat hConjugacy hLang hCycles chi hchi z hgraph
  refine ⟨SourceLinearRationalGraphSubgroupR6.subgroupM_proper F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang z.val hgraph a0 ha0 hne,?_⟩
  exact SourceLinearMixedRegularConclusionR8.exists_extension F L p
    (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang z hgraph psi V hSigned hGalois hCovariance
    hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hn3 f hq chi hgraphE hseries

end Feit.SourcePublishedMovedGraphRegularConclusionsR8.Linear

namespace Feit.SourcePublishedMovedGraphRegularConclusionsR8.Unitary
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
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (z.val*x⁻¹)=
    weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x)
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
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph
local notation "hW" => SourceUnitaryCentralizerLangR7.graph_fibers F L (FiniteTorusDualLabelsR3.commonLevel n) n lam z.val hgraph
local notation "D" => SourceUnitaryConcreteDualR7.datum F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn W hW
local notation "s" => SourceUnitarySimultaneousDualR7.lowerParameter F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam z hgraph hn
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
  (g : CenteredStandardUnitaryGroupR3.standardGU F K hquad n)
  (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) chi=chi)
local notation "hgraphE" => (StandardUnitaryStabilizerImageR7.pure_graph_mem_iff F K hquad n hKL hn3 chi).mpr ⟨g,hfix⟩
local notation "k0" => f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)

local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "act" => StandardUnitaryRegularExtensionR8.action F K hquad n p

local instance finiteSU : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hE2 hrho hEval hColumn hNat hCycles hOddCycles hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hPerfect hSimple hn3 hq hfix in
theorem exists_proper_extension
    (a0 : Lˣ) (ha0 : weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam a0≠0)
    (hne : a0⁻¹*(z.val*a0⁻¹)∉WeightedScalarStabilizerR6.stabilizer
      (weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam))
    (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho) :
    M<⊤ ∧
    ∃c1 : fixedTorus (inverseFrobenius F L) 1,∃hc1 : ∀x,weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k0) x)=weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x,
    ∃c2 : fixedTorus (inverseFrobenius F L) 1,∃hc2 : ∀x,weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) (FiniteTorusDualLabelsR3.commonLevel n) n lam x,
    let a := SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn false k0 c1 hc1 hLang K hquad iK f
    let t := SourceUnitaryRegularSourceWordR8.sourceWord F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn true 0 c2 hc2 hLang K hquad iK f
    let B0 := SourceUnitaryRegularWordCoverR8.B0 F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK W p a t
    let lact := SourceUnitaryMixedRegularCovarianceR8.lowerHom F L p (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK f hq z hgraph psi V hCovariance hConjugacy hEquivariance false true k0 0 c1 c2 hc1 hc2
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
  have hseries := SourceOriginalProperLeviSeriesR8.unitary_mixed h hb hJordan F L K hquad iK hGrove p psi U hE2
    n hn lam rho hrho V hEval hColumn hNat hConjugacy hLang hCycles hOddCycles chi hchi z hgraph
  refine ⟨SourceUnitaryRationalProperR6.subgroupM_proper F L (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK z hgraph hn3 a0 ha0 hne,?_⟩
  exact SourceUnitaryMixedRegularConclusionR8.exists_extension F L p
    (FiniteTorusDualLabelsR3.commonLevel n) n lam hn hLang K hquad iK z hgraph psi V hSigned hGalois hCovariance
    hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hn3 f hq chi hgraphE hseries

end Feit.SourcePublishedMovedGraphRegularConclusionsR8.Unitary
