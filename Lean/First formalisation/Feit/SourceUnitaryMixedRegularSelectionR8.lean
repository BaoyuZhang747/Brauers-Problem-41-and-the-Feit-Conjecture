import Feit.SourceUnitaryMixedCompensatedSelectionR8
import Feit.SourceUnitaryMixedRegularCovarianceR8
import Feit.SourceUnitaryRegularCharacterCoverR8

/-! The SAME selected original beta has its actual lower stabilizer in the
whole finite regular B0, not just on the chosen generators. The genuine
regular extension retains the scalar kernel and the proved A=N*B cover. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryMixedRegularSelectionR8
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
local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "hW" => SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "D" => SourceUnitaryConcreteDualR7.datum F L d n lam hn W hW
local notation "s" => SourceUnitarySimultaneousDualR7.lowerParameter F L p d n lam z hgraph hn
local notation "eN" => standardEquiv F L d n lam hn W hW hLang K hquad iK
local notation "eM" => lowerStandardEquiv F L d n lam hn W hW hLang K hquad iK
local notation "M" => rationalM F L d n lam hn hLang K hquad iK W
local notation "incl" => lower_inclusion F L d n lam hn W hW hLang K hquad iK


variable [Algebra (ZMod p) K] (f : ℕ) (hq : Nat.card F=p^f)
  (b₁ b₂ : Bool) (k₁ k₂ : ℕ) (c₁ c₂ : fixedTorus (inverseFrobenius F L) 1)
  (hc₁ : ∀x,weight L (inverseFrobenius F L) d n lam
    (c₁.val*ScalarLabelOptionalFieldR7.unitAction L b₁ (iterateFrobeniusEquiv L p k₁) x)=weight L (inverseFrobenius F L) d n lam x)
  (hc₂ : ∀x,weight L (inverseFrobenius F L) d n lam
    (c₂.val*ScalarLabelOptionalFieldR7.unitAction L b₂ (iterateFrobeniusEquiv L p k₂) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "a" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn b₁ k₁ c₁ hc₁ hLang K hquad iK f
local notation "t" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn b₂ k₂ c₂ hc₂ hLang K hquad iK f
local notation "B0" => SourceUnitaryRegularWordCoverR8.B0 F L d n lam hn hLang K hquad iK W p a t
local notation "act" => StandardUnitaryRegularExtensionR8.action F K hquad n p
local notation "lact" => SourceUnitaryMixedRegularCovarianceR8.lowerHom F L p d n lam hn hLang K hquad iK f hq z hgraph psi U hCovariance hConjugacy hEquivariance b₁ b₂ k₁ k₂ c₁ c₂ hc₁ hc₂
local notation "R" => ClassicalDLOriginalCovarianceR8.induction F L p psi U D (standardSU F K hquad n) M eN eM
local notation "S" => ClassicalDLOriginalCovarianceR8.lowerSeries F L p psi U D M eM s
local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p

include hclosed hp hchar hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift in
theorem exists_beta_whole (chi : Irr (standardSU F K hquad n))
    (hchi : pullbackIrr eN chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃beta : Irr M,
      pullbackIrr eM beta∈series p psi U D true s ∧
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
          RegularExtensionCharacterStabilizersR8.betaStabilizer Ext M B0 lact beta := by
  obtain ⟨beta,hbeta⟩ := SourceUnitaryMixedCompensatedSelectionR8.exists_beta F L p d n lam hn hLang K hquad iK z hgraph psi U hSigned hGalois hCovariance hPartition hConjugacy hEquivariance hNormalizer hLift chi hchi
  have hwhole : ∀x : B0,Irr.automorphism (act x.val) chi=chi ↔Irr.automorphism (lact x) beta=beta := by
    intro x
    apply CharacterCovarianceSubgroupR8.fixed_iff (standardSU F K hquad n) M R S
      ⟨(act x.val,lact x),SourceUnitaryMixedRegularCovarianceR8.whole_compatible F L p d n lam hn hLang K hquad iK f hq z hgraph psi U hCovariance hConjugacy hEquivariance b₁ b₂ k₁ k₂ c₁ c₂ hc₁ hc₂ x⟩ chi beta hbeta.1
    · intro g
      simpa only [ClassicalDLOriginalCovarianceR8.induction,MulEquiv.apply_symm_apply] using hbeta.2.1 ((eN).symm g)
    · intro gamma hgamma heq
      apply hbeta.2.2.2.1 gamma hgamma
      intro g
      simpa only [ClassicalDLOriginalCovarianceR8.induction,MulEquiv.symm_apply_apply] using heq (eN g)
  have hB : RegularExtensionCharacterStabilizersR8.betaStabilizer Ext M B0 lact beta=
      SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad iK W p chi a t :=
    RegularExtensionCharacterStabilizersR8.betaStabilizer_eq_lower (standardSU F K hquad n) Ext act M chi B0 lact beta hwhole
  refine ⟨beta,hbeta.1,hbeta.2.1,hbeta.2.2.1,hbeta.2.2.2.1,hbeta.2.2.2.2.1,hwhole,hB,?_⟩
  rw [hB]
  exact SourceUnitaryRegularCharacterCoverR8.A_eq_special_sup_B F L d n lam hn hLang K hquad iK W p hW chi a t

end Feit.SourceUnitaryMixedRegularSelectionR8
