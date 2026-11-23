import Feit.SourceLinearMixedRegularSelectionR8
import Feit.SourceLinearMixedRegularGeneratorsR8
import Feit.SourceLinearMixedRegularIntersectionR8
import Feit.SourceLinearRegularCentralizerR8

/-! Original arbitrary upper-series character: actual regular extension, SAME
beta, full automorphism-stabilizer image, exact special intersection and
entire scalar centralizer. No multiplicity/action/cover premise is supplied.
The smaller field-image/skew and virtual-projective conclusions are separate. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceLinearMixedRegularConclusionR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearConcretePrimalR7 SourceLinearRationalSpecialActionsR6
open SourceLinearRationalWeightSubgroupR6
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalRationalSeriesConjugacyInterfaceR7 ClassicalBlockDLCovarianceInterfaceR7
open VirtualFiberProduct


variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)

  (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)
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
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceLinearCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "D" => SourceLinearConcreteDualR7.datum F L d n lam hn W hW
local notation "s" => SourceLinearSimultaneousDualR7.lowerParameter F L p d n lam z hgraph hn
local notation "eN" => standardEquiv F L d n lam hn W hW hLang 
local notation "eM" => lowerStandardEquiv F L d n lam hn W hW hLang 
local notation "M" => rationalM F L d n lam hn hLang  W
local notation "incl" => lower_inclusion F L d n lam hn W hW hLang 


variable [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hgraphE : StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n)) ∈StandardLinearStabilizerImageR7.image F (Fin n) chi)
local notation "k0" => f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa using hn3) chi)

local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "act" => StandardLinearRegularExtensionR8.action F n p

include hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hPerfect hSimple hn3 hq hgraphE in
theorem exists_extension (hchi : pullbackIrr eN chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃c1 : fixedTorus (scalarFrobenius F L) 1,∃hc1 : ∀x,weight L (scalarFrobenius F L) d n lam (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k0) x)=weight L (scalarFrobenius F L) d n lam x,
    ∃c2 : fixedTorus (scalarFrobenius F L) 1,∃hc2 : ∀x,weight L (scalarFrobenius F L) d n lam (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) d n lam x,
    let a := SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k0 c1 hc1 hLang
    let t := SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang
    let B0 := SourceLinearRegularWordCoverR8.B0 F L d n lam hn hLang W p a t
    let lact := SourceLinearMixedRegularCovarianceR8.lowerHom F L p d n lam hn hLang z hgraph psi U hCovariance hConjugacy hEquivariance false true k0 0 c1 c2 hc1 hc2
    ∃beta : Irr M,
    (pullbackIrr eM beta∈series p psi U D true s ∧
      (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM beta).closureValue g : ℂ)) ∧
      chi.field≤beta.field ∧
      (∀gamma : Irr M,pullbackIrr eM gamma∈series p psi U D true s →
        (∀g,chi (eN g)=(sign p psi U D*U.induction D (pullbackIrr eM gamma).closureValue g : ℂ)) →gamma=beta) ∧
      (∀(g : SpecialLinearGroup (Fin n) F)(hg : ClassicalSpecialNormalizerR7.specialNormalizes F L D ((eN).symm g)),
        Irr.automorphism (ClassicalDLOriginalNormalizerActionR7.action F L D (SpecialLinearGroup (Fin n) F) M eN eM incl g hg) beta=beta ↔g∈M) ∧
      (∀x : B0,Irr.automorphism (act x.val) chi=chi ↔Irr.automorphism (lact x) beta=beta) ∧
      RegularExtensionCharacterStabilizersR8.betaStabilizer Ext M B0 lact beta=
        SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang W p chi a t ∧
      SourceLinearRegularCharacterCoverR8.A F n p chi a t=
        (StandardLinearRegularExtensionR8.special F n p).range⊔
          RegularExtensionCharacterStabilizersR8.betaStabilizer Ext M B0 lact beta) ∧
    (SourceLinearRegularCharacterCoverR8.A F n p chi a t).map act=SelectorStabilizerGeometryR2.automorphisms chi ∧
    (SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang W p chi a t).comap (StandardLinearRegularExtensionR8.special F n p)=M ∧
    StandardLinearRegularExtensionR8.scalars F n p≤SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang W p chi a t ∧
    Subgroup.centralizer ((StandardLinearRegularExtensionR8.special F n p).range : Set Ext)⊓(SourceLinearRegularCharacterCoverR8.A F n p chi a t)=StandardLinearRegularExtensionR8.scalars F n p := by
  obtain ⟨c1,hc1,c2,hc2,hfull⟩ := SourceLinearMixedRegularGeneratorsR8.exists_generators F L p d n lam hn hLang psi U hEquivariance hPartition hAmbient z hgraph hKL hn3 f hq chi hgraphE hchi
  refine ⟨c1,hc1,c2,hc2,?_⟩
  dsimp only
  obtain ⟨beta,hbeta⟩ := SourceLinearMixedRegularSelectionR8.exists_beta_whole F L p d n lam hn hLang z hgraph psi U hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift false true k0 0 c1 c2 hc1 hc2 chi hchi
  refine ⟨beta,hbeta,hfull,?_,?_,?_⟩
  · exact SourceLinearMixedRegularIntersectionR8.B_special_preimage F L p d n lam hn hLang z hgraph false k0 c1 hc1 true 0 c2 hc2 chi
  · exact SourceLinearRegularCentralizerR8.scalars_le_B F L d n lam hn hLang W p hKL hn3 chi _ _
  · exact SourceLinearRegularCentralizerR8.centralizer_inter_A F n p hKL hn3 chi _ _

end Feit.SourceLinearMixedRegularConclusionR8
