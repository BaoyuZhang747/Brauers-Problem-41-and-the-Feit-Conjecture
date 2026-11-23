import Feit.SourceLinearMixedCompensatedSelectionR8
import Feit.SourceLinearMixedRegularCovarianceR8
import Feit.SourceLinearRegularCharacterCoverR8

/-! The SAME selected original beta has its actual lower stabilizer in the
whole finite regular B0, not just on the chosen generators. The genuine
regular extension retains the scalar kernel and the proved A=N*B cover. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearMixedRegularSelectionR8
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
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceLinearCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "D" => SourceLinearConcreteDualR7.datum F L d n lam hn W hW
local notation "s" => SourceLinearSimultaneousDualR7.lowerParameter F L p d n lam z hgraph hn
local notation "eN" => standardEquiv F L d n lam hn W hW hLang 
local notation "eM" => lowerStandardEquiv F L d n lam hn W hW hLang 
local notation "M" => rationalM F L d n lam hn hLang  W
local notation "incl" => lower_inclusion F L d n lam hn W hW hLang 


variable [Algebra (ZMod p) F]
  (b₁ b₂ : Bool) (k₁ k₂ : ℕ) (c₁ c₂ : fixedTorus (scalarFrobenius F L) 1)
  (hc₁ : ∀x,weight L (scalarFrobenius F L) d n lam
    (c₁.val*ScalarLabelOptionalFieldR7.unitAction L b₁ (iterateFrobeniusEquiv L p k₁) x)=weight L (scalarFrobenius F L) d n lam x)
  (hc₂ : ∀x,weight L (scalarFrobenius F L) d n lam
    (c₂.val*ScalarLabelOptionalFieldR7.unitAction L b₂ (iterateFrobeniusEquiv L p k₂) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "a" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b₁ k₁ c₁ hc₁ hLang
local notation "t" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b₂ k₂ c₂ hc₂ hLang
local notation "B0" => SourceLinearRegularWordCoverR8.B0 F L d n lam hn hLang W p a t
local notation "act" => StandardLinearRegularExtensionR8.action F n p
local notation "lact" => SourceLinearMixedRegularCovarianceR8.lowerHom F L p d n lam hn hLang z hgraph psi U hCovariance hConjugacy hEquivariance b₁ b₂ k₁ k₂ c₁ c₂ hc₁ hc₂
local notation "R" => ClassicalDLOriginalCovarianceR8.induction F L p psi U D (SpecialLinearGroup (Fin n) F) M eN eM
local notation "S" => ClassicalDLOriginalCovarianceR8.lowerSeries F L p psi U D M eM s
local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p

include hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift in
theorem exists_beta_whole (chi : Irr (SpecialLinearGroup (Fin n) F))
    (hchi : pullbackIrr eN chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃beta : Irr M,
      pullbackIrr eM beta∈series p psi U D true s ∧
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
          RegularExtensionCharacterStabilizersR8.betaStabilizer Ext M B0 lact beta := by
  obtain ⟨beta,hbeta⟩ := SourceLinearMixedCompensatedSelectionR8.exists_beta F L p d n lam hn hLang z hgraph psi U hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift chi hchi
  have hwhole : ∀x : B0,Irr.automorphism (act x.val) chi=chi ↔Irr.automorphism (lact x) beta=beta := by
    intro x
    apply CharacterCovarianceSubgroupR8.fixed_iff (SpecialLinearGroup (Fin n) F) M R S
      ⟨(act x.val,lact x),SourceLinearMixedRegularCovarianceR8.whole_compatible F L p d n lam hn hLang z hgraph psi U hCovariance hConjugacy hEquivariance b₁ b₂ k₁ k₂ c₁ c₂ hc₁ hc₂ x⟩ chi beta hbeta.1
    · intro g
      simpa only [ClassicalDLOriginalCovarianceR8.induction,MulEquiv.apply_symm_apply] using hbeta.2.1 ((eN).symm g)
    · intro gamma hgamma heq
      apply hbeta.2.2.2.1 gamma hgamma
      intro g
      simpa only [ClassicalDLOriginalCovarianceR8.induction,MulEquiv.symm_apply_apply] using heq (eN g)
  have hB : RegularExtensionCharacterStabilizersR8.betaStabilizer Ext M B0 lact beta=
      SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang W p chi a t :=
    RegularExtensionCharacterStabilizersR8.betaStabilizer_eq_lower (SpecialLinearGroup (Fin n) F) Ext act M chi B0 lact beta hwhole
  refine ⟨beta,hbeta.1,hbeta.2.1,hbeta.2.2.1,hbeta.2.2.2.1,hbeta.2.2.2.2.1,hwhole,hB,?_⟩
  rw [hB]
  exact SourceLinearRegularCharacterCoverR8.A_eq_special_sup_B F L d n lam hn hLang W p hW chi a t

end Feit.SourceLinearMixedRegularSelectionR8
