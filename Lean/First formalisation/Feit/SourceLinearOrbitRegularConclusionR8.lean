import Feit.SourceLinearOrbitRegularSelectionR8
import Feit.SourceLinearOrbitRegularGeneratorsR8
import Feit.SourceLinearOrbitRegularIntersectionR8
import Feit.SourceLinearRegularCentralizerR8

/-! Original arbitrary upper-series character: actual regular extension, SAME
beta, full automorphism-stabilizer image, exact special intersection and
entire scalar centralizer. No multiplicity/action/cover premise is supplied.
The smaller field-image/skew and virtual-projective conclusions are separate. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceLinearOrbitRegularConclusionR8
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
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam
local notation "hW" => SourceLinearCentralizerLangR7.orbit_fibers F L d n lam
local notation "D" => SourceLinearConcreteDualR7.datum F L d n lam hn W hW
local notation "s" => SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p d n lam hn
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
  (hno : StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n)) ∉StandardLinearStabilizerImageR7.image F (Fin n) chi)
local notation "k0" => f/Nat.card (StandardLinearStabilizerImageR7.image F (Fin n) chi)

local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "act" => StandardLinearRegularExtensionR8.action F n p

include hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift hAmbient hKL hPerfect hSimple hn3 hq hno in
theorem exists_extension (hchi : pullbackIrr eN chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃b : Bool,∃c : fixedTorus (scalarFrobenius F L) 1,∃hc : ∀x,weight L (scalarFrobenius F L) d n lam (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k0) x)=weight L (scalarFrobenius F L) d n lam x,
    let a := SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k0 c hc hLang
    let t := SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k0 c hc hLang
    let B0 := SourceLinearRegularWordCoverR8.B0 F L d n lam hn hLang W p a t
    let lact := SourceLinearOrbitRegularCovarianceR8.lowerHom F L p d n lam hn hLang psi U hCovariance hConjugacy hEquivariance b b k0 k0 c c hc hc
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
  obtain ⟨b,c,hc,hfull⟩ := SourceLinearOrbitRegularGeneratorsR8.exists_generators F L p d n lam hn hLang psi U hEquivariance hPartition hAmbient hKL hn3 f hq chi hno hchi
  refine ⟨b,c,hc,?_⟩
  dsimp only
  obtain ⟨beta,hbeta⟩ := SourceLinearOrbitRegularSelectionR8.exists_beta_whole F L p d n lam hn hLang psi U hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift b b k0 k0 c c hc hc chi hchi
  refine ⟨beta,hbeta,hfull,?_,?_,?_⟩
  · exact SourceLinearOrbitRegularIntersectionR8.B_special_preimage F L p d n lam hn hLang b k0 c hc b k0 c hc chi
  · exact SourceLinearRegularCentralizerR8.scalars_le_B F L d n lam hn hLang W p hKL hn3 chi _ _
  · exact SourceLinearRegularCentralizerR8.centralizer_inter_A F n p hKL hn3 chi _ _

end Feit.SourceLinearOrbitRegularConclusionR8
