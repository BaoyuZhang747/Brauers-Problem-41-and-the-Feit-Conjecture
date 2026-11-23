import Feit.SourceUnitaryMixedRegularSelectionR8
import Feit.SourceUnitaryMixedRegularGeneratorsR8
import Feit.SourceUnitaryMixedRegularIntersectionR8
import Feit.SourceUnitaryRegularCentralizerR8

/-! Original arbitrary upper-series character: actual regular extension, SAME
beta, full automorphism-stabilizer image, exact special intersection and
entire scalar centralizer. No multiplicity/action/cover premise is supplied.
The smaller field-image/skew and virtual-projective conclusions are separate. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceUnitaryMixedRegularConclusionR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryConcretePrimalR7 SourceUnitaryRationalSpecialActionsR6
open SourceUnitaryRationalSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open VirtualFiberProduct
open CenteredStandardSpecialUnitaryR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (iK : K →ₐ[F] L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
  (psi : SourceFiniteFieldConventionR5.Convention L p) (U : PublishedSource F L p psi)
  (hSigned : SignedSeriesBijectionInput p psi U)
  (hGalois : DLGaloisCommutationInput p psi U)
  (hCovariance : DLAutomorphismCommutationInput F L p psi U)
  (hPartition : RationalSeriesPartitionInput p psi U)
  (hConjugacy : RationalSeriesConjugacyInput F L p psi U)
  (hEquivariance : SeriesEquivarianceInput p psi U)
  (hNormalizer : OrdinarySeriesNormalizerInput p psi U)
  (hLift : PrimalRelativeNormalizerLiftInput (F:=F) (L:=L))
  (hAmbient : ClassicalAmbientDLEquivarianceInterfaceR8.AmbientSeriesEquivarianceInput p psi U)
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "D" => SourceUnitaryConcreteDualR7.datum F L d n lam hn W hW
local notation "s" => SourceUnitarySimultaneousDualR7.lowerParameter F L p d n lam z hgraph hn
local notation "eN" => standardEquiv F L d n lam hn W hW hLang K hquad iK
local notation "eM" => lowerStandardEquiv F L d n lam hn W hW hLang K hquad iK
local notation "M" => rationalM F L d n lam hn hLang K hquad iK W
local notation "incl" => lower_inclusion F L d n lam hn W hW hLang K hquad iK


variable [Algebra (ZMod p) K]
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (standardSU F K hquad n))
  (hgraphE : SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) ∈StandardUnitaryStabilizerImageR7.image F K hquad n chi)
local notation "k0" => f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)

local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "act" => StandardUnitaryRegularExtensionR8.action F K hquad n p

include hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hPerfect hSimple hn3 hq hgraphE in
theorem exists_extension (hchi : pullbackIrr eN chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃c1 : fixedTorus (inverseFrobenius F L) 1,∃hc1 : ∀x,weight L (inverseFrobenius F L) d n lam (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k0) x)=weight L (inverseFrobenius F L) d n lam x,
    ∃c2 : fixedTorus (inverseFrobenius F L) 1,∃hc2 : ∀x,weight L (inverseFrobenius F L) d n lam (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) d n lam x,
    let a := SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k0 c1 hc1 hLang K hquad iK f
    let t := SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad iK f
    let B0 := SourceUnitaryRegularWordCoverR8.B0 F L d n lam hn hLang K hquad iK W p a t
    let lact := SourceUnitaryMixedRegularCovarianceR8.lowerHom F L p d n lam hn hLang K hquad iK f hq z hgraph psi U hCovariance hConjugacy hEquivariance false true k0 0 c1 c2 hc1 hc2
    ∃beta : Irr M,
    (pullbackIrr eM beta∈series p psi U D true s ∧
      (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM beta).closureValue g : ℂ)) ∧
      chi.field≤beta.field ∧
      (∀gamma : Irr M,pullbackIrr eM gamma∈series p psi U D true s →
        (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM gamma).closureValue g : ℂ)) →gamma=beta) ∧
      (∀(g : standardSU F K hquad n)(hg : ClassicalSpecialNormalizerR7.specialNormalizes F L D ((eN).symm g)),
        Irr.automorphism (ClassicalDLOriginalNormalizerActionR7.action F L D (standardSU F K hquad n) M eN eM incl g hg) beta=beta ↔g∈M) ∧
      (∀x : B0,Irr.automorphism (act x.val) chi=chi ↔Irr.automorphism (lact x) beta=beta) ∧
      RegularExtensionCharacterStabilizersR8.betaStabilizer Ext M B0 lact beta=
        SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad iK W p chi a t ∧
      SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi a t=
        (StandardUnitaryRegularExtensionR8.special F K hquad n p).range⊔
          RegularExtensionCharacterStabilizersR8.betaStabilizer Ext M B0 lact beta) ∧
    (SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi a t).map act=SelectorStabilizerGeometryR2.automorphisms chi ∧
    (SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad iK W p chi a t).comap (StandardUnitaryRegularExtensionR8.special F K hquad n p)=M ∧
    StandardUnitaryRegularExtensionR8.scalars F K hquad n p≤SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad iK W p chi a t ∧
    Subgroup.centralizer ((StandardUnitaryRegularExtensionR8.special F K hquad n p).range : Set Ext)⊓(SourceUnitaryRegularCharacterCoverR8.A F K hquad n p chi a t)=StandardUnitaryRegularExtensionR8.scalars F K hquad n p := by
  obtain ⟨c1,hc1,c2,hc2,hfull⟩ := SourceUnitaryMixedRegularGeneratorsR8.exists_generators F L p d n lam hn hLang K hquad iK psi U hEquivariance hPartition hAmbient z hgraph hKL hn3 f hq chi hgraphE hchi
  refine ⟨c1,hc1,c2,hc2,?_⟩
  dsimp only
  obtain ⟨beta,hbeta⟩ := SourceUnitaryMixedRegularSelectionR8.exists_beta_whole F L p d n lam hn hLang K hquad iK z hgraph psi U hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift f hq false true k0 0 c1 c2 hc1 hc2 chi hchi
  refine ⟨beta,hbeta,hfull,?_,?_,?_⟩
  · exact SourceUnitaryMixedRegularIntersectionR8.B_special_preimage F L p d n lam hn hLang K hquad iK f hq z hgraph false k0 c1 hc1 true 0 c2 hc2 chi
  · exact SourceUnitaryRegularCentralizerR8.scalars_le_B F L d n lam hn hLang K hquad iK W p hKL hn3 chi _ _
  · exact SourceUnitaryRegularCentralizerR8.centralizer_inter_A (F:=F) (K:=K) (hquad:=hquad) (n:=n) (p:=p) hKL hn3 chi _ _

end Feit.SourceUnitaryMixedRegularConclusionR8
