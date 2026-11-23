import Feit.SourceMixedOriginalSignedPairingR8
import Feit.SkewLeviGeneratedCoverEndpointR9
import Feit.SkewLeviOriginalContractionTransportR9

/-! The full finite common cover for the original source characters on the
actual subgroup NN join BB. Upper BB-invariance is derived from its literal
character-stabilizer definition. SAME original beta, actual lower conjugation,
properness, field inclusion and genuine signed contraction remain explicit.
This is a conditional finite endpoint, not a Stage C or manuscript closure. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceMixedOriginalCommonCoverR9

private theorem invariant_transport {A N0 : Type} [Group A] [Group N0]
    (N B : Subgroup A) [N.Normal] (eN : N0 ≃* N) (phi : A →* MulAut N0)
    (he : ∀ a n,eN (phi a n)=conjugationAction N a (eN n))
    (chi : Irr N0) (hfix : ∀ b : B,Irr.automorphism (phi b.val) chi=chi)
    (b : B) (n : N) :
    VirtualFiberProduct.pullbackIrr eN.symm chi (conjugationAction N b.val n)=
      VirtualFiberProduct.pullbackIrr eN.symm chi n := by
  obtain ⟨n,rfl⟩ := eN.surjective n
  simp only [VirtualFiberProduct.pullbackIrr_apply,←he,MulEquiv.symm_apply_apply]
  exact (Irr.automorphism_eq_self_iff _ _).mp (hfix b) n

private theorem lower_invariant_transport {A M0 : Type} [Group A] [Group M0]
    (N B : Subgroup A) [N.Normal] (eM : M0 ≃* (N ⊓ B : Subgroup A))
    (beta : Irr M0)
    (hb : ∀ b : B,∀m : M0,
      beta (eM.symm (CoprimeMultiplicitySourceGeometryR2.intersectionAction N B b (eM m)))=beta m)
    (b : B) (m : N.subgroupOf B) :
    VirtualFiberProduct.pullbackIrr (SkewLeviOriginalContractionTransportR9.lowerEquiv N B eM).symm beta
      (conjugationAction (N.subgroupOf B) b m)=
    VirtualFiberProduct.pullbackIrr (SkewLeviOriginalContractionTransportR9.lowerEquiv N B eM).symm beta m := by
  simp only [VirtualFiberProduct.pullbackIrr_apply]
  change beta (eM.symm (CoprimeMultiplicitySourceGeometryR2.intersectionAction N B b
      (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N B m)))=
    beta (eM.symm (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N B m))
  simpa only [eM.apply_symm_apply] using
    hb b (eM.symm (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N B m))

end Feit.SourceMixedOriginalCommonCoverR9

namespace Feit.SourceMixedOriginalCommonCoverR9.Linear

local instance overFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
open SourceOptionalWordMatrixR8 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable [Algebra (ZMod p) F]
open SourceLinearFixedReindexR6

variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)

local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang W
local notation "MM" => SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang W
local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p
local notation "sp" => StandardLinearRegularExtensionR8.special F n p
local notation "actG" => StandardLinearRegularMatrixR8.regularGAction F n p
local notation "s" => SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
local notation "E0" => StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa using hn3) chi
local notation "r0" => Nat.card E0
variable (k : ℕ)
variable (c1 : fixedTorus (scalarFrobenius F L) 1)
  (hc1 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)
  (c2 : fixedTorus (scalarFrobenius F L) 1)
  (hc2 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "a" => (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang : Ext)
local notation "t" => (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang : Ext)
local notation "B0" => SourceLinearRegularWordCoverR8.B0 F L d n lam hn hLang W p a t
local notation "pi" => StandardLinearRegularPreferredR8.fieldProjection F n p
local notation "right" => StandardLinearRegularPreferredR8.right F n p
local notation "field" => MonoidHom.snd (Multiplicative (ZMod 2)) (F≃ₐ[ZMod p]F)

local notation "act" => StandardLinearRegularExtensionR8.action F n p
local notation "BB" => SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang W p chi a t

local notation "Q" => (SourceLinearMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi : Subgroup (F≃ₐ[ZMod p]F))
local notation "J1" => SourceLinearMixedRegularFieldImageR8.B1 F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi

local notation "r" => Nat.card Q
local notation "B00" => SourceLinearB00AlgebraicActionR8.subgroup F L p d n lam hn hLang W c2 hc2
local notation "Kact" => SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang W c2 hc2
local notation "Uact" => SourceLinearB00StrictSchemeR8.strictAction F L p d n lam hn hLang z hgraph c2 hc2
local notation "ui" => SourceLinearB00StrictSchemeR8.inclusion F L d n lam hn hLang z hgraph
local notation "psiOf" => StandardRegularPrimeSchemeR8.Linear.morphism F L n p
local notation "Fscheme" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1


local notation "H" => (J1).subgroupOf BB


local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "eta0" => StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq
local notation "phi" => (act).comp (BB).subtype
local notation "KH" => SourceMixedQuotientSchemeR8.Linear.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)


local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) (W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm)
local notation "UH" => SourceMixedQuotientSchemeR8.Linear.strictAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)



local notation "NN" => (sp).range
local instance specialNormal : (NN).Normal :=
  EmbeddedNormalFiberCoordinatesR8.range_normal sp act
    (StandardLinearRegularExtensionR8.special_conjugation F n p)
local notation "eta" => SourceMixedFiberCoordinatesR8.Linear.embedding (F:=F) (L:=L) (p:=p) (n:=n) (f:=f) (hq:=hq)
local notation "WF" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "hC" => SourceMixedFiberCoordinatesR8.Linear.centralizer_le_B (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3)


local notation "ee" => EmbeddedNormalFiberCoordinatesR8.rangeEquiv sp (StandardLinearRegularExtensionR8.special_injective F n p)


open ClassicalCompactSupportInterfaceR8
open VirtualFiberProduct FiniteBimoduleContractionR8
local notation "lower" => SourceMixedFixedCompactSupportR8.Linear.lowerEquiv (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)

local notation "lower0" => SkewLeviOriginalContractionTransportR9.lowerEquiv NN BB lower
local notation "AA0" => SkewLeviFiberCoverRestrictionR9.cover NN BB
local notation "NN0" => SkewLeviFiberCoverRestrictionR9.normal NN BB
local notation "BB0" => SkewLeviFiberCoverRestrictionR9.lower NN BB
local notation "eCoverN" => SkewLeviFiberCoverRestrictionR9.normalEquiv NN BB
local notation "eCoverM" => SkewLeviFiberCoverRestrictionR9.lowerIntersectionEquiv NN BB
local notation "hCC0" => SkewLeviFiberCoverRestrictionR9.centralizer_le_lower NN BB hC
local notation "chiCover" => VirtualFiberProduct.pullbackIrr eCoverN (VirtualFiberProduct.pullbackIrr (ee).symm chi)

theorem original_finite_common_cover
    (C : PublishedCompactSupport L p) (X : Geometry L) (ell : CoefficientPrime p)
    (action : OddDualityFiberGeometryR2.Ambient NN BB →* Aut X.obj)
    (hdiag : ∀ c : VirtualDiagonalCentralizer.centralizer NN,
      action (VirtualDiagonalCentralizer.diagonalInclusion NN BB hC c)=1)
    (shift : ℕ) (beta : Irr MM) (hInt : IntegerTraceInput C)
    (hproper : NN ⊓ BB < NN)
    (hbeta : ∀b : BB,∀m : MM,beta ((lower).symm
      (CoprimeMultiplicitySourceGeometryR2.intersectionAction NN BB b (lower m)))=beta m)
    (hfields : chi.field ≤ beta.field)
    (hcomparison : FiniteBimoduleContractionR8.contract
      (fun x : (SpecialLinearGroup (Fin n) F) × MM => eulerTrace C X ell action
        (OddDualityFiberGeometryR2.normalInclusion NN BB (ee x.1,lower x.2)))
      (beta : MM → ℂ)=fun n => (-1:ℂ)^shift*chi n)
    (hBrauer : ∀ (GG : Type) [Group GG] [Finite GG],BrauerRealisationInput GG) :
    ∃ (Z : Type) (cZ : CommGroup Z) (fZ : Finite Z),
      letI : CommGroup Z := cZ
      letI : Finite Z := fZ
      ∃ α : NormalizedCentralCocycle (AA0 ⧸ NN0) Z,
        Function.Surjective (CentralCocycleExtension.projection NN0 α) ∧
        Function.Injective (CentralCocycleExtension.normalInclusion NN0 α) ∧
        (∀ n : NN0, CentralCocycleExtension.projection NN0 α (CentralCocycleExtension.normalInclusion NN0 α n) = (n : AA0)) ∧
        CentralCocycleExtension.lower NN0 α BB0 = (BB0).comap (CentralCocycleExtension.projection NN0 α) ∧
        CentralCocycleExtension.normal NN0 α ⊔ CentralCocycleExtension.lower NN0 α BB0 = ⊤ ∧
        CentralCocycleExtension.normal NN0 α ⊓ CentralCocycleExtension.lower NN0 α BB0 = ((BB0).subgroupOf NN0).map (CentralCocycleExtension.normalInclusion NN0 α) ∧
        CentralCocycleExtension.normal NN0 α ⊓ CentralCocycleExtension.lower NN0 α BB0 < CentralCocycleExtension.normal NN0 α ∧
        (CentralCocycleExtension.projection NN0 α).ker ≤ Subgroup.center (CentralCocycleExtension.Extension NN0 α) ∧
        Subgroup.centralizer (CentralCocycleExtension.normal NN0 α : Set (CentralCocycleExtension.Extension NN0 α)) =
          (Subgroup.centralizer (NN0 : Set AA0)).comap (CentralCocycleExtension.projection NN0 α) ∧
        Subgroup.centralizer (CentralCocycleExtension.normal NN0 α : Set (CentralCocycleExtension.Extension NN0 α)) ≤ CentralCocycleExtension.lower NN0 α BB0 ∧
        ∃ X : Irr (CentralCocycleExtension.Extension NN0 α), ∃ Y : Irr (CentralCocycleExtension.lower NN0 α BB0),
          (∀ n : NN0, X (CentralCocycleExtension.normalInclusion NN0 α n) = chiCover n) ∧
          (∀ m : (NN0).subgroupOf BB0, Y (CentralCocycleExtension.lowerNormalInclusion NN0 α BB0 m) = (VirtualFiberProduct.pullbackIrr eCoverM (VirtualFiberProduct.pullbackIrr (lower0).symm beta)) m) ∧
          (∀ c : Subgroup.centralizer (CentralCocycleExtension.normal NN0 α : Set (CentralCocycleExtension.Extension NN0 α)),
            X c.val / X 1 =
              Y ⟨c.val, CentralCocycleExtension.centralizer_normal_le_lower NN0 α BB0 hCC0 c.property⟩ / Y 1) ∧
          (∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
            FixesFieldInCyclotomicClosure ((VirtualFiberProduct.pullbackIrr eCoverM (VirtualFiberProduct.pullbackIrr (lower0).symm beta))).field σ →
            ∃ tau : (CentralCocycleExtension.Extension NN0 α ⧸ CentralCocycleExtension.normal NN0 α) →* ℂˣ,
              Irr.galoisConjugate (hBrauer (CentralCocycleExtension.Extension NN0 α)) σ X =
                X.twist (tau.comp (QuotientGroup.mk' (CentralCocycleExtension.normal NN0 α))) ∧
              Irr.galoisConjugate (hBrauer (CentralCocycleExtension.lower NN0 α BB0)) σ Y =
                Y.twist (tau.comp ((QuotientGroup.mk' (CentralCocycleExtension.normal NN0 α)).comp (CentralCocycleExtension.lower NN0 α BB0).subtype))) := by
  exact SkewLeviGeneratedCoverEndpointR9.exists_finite_central_cover
    C X ell NN BB hC action hdiag shift
    (VirtualFiberProduct.pullbackIrr (ee).symm chi)
    (VirtualFiberProduct.pullbackIrr (lower0).symm beta)
    (Fact.out : p.Prime) hInt hproper
    (invariant_transport NN BB ee act
      (EmbeddedNormalFiberCoordinatesR8.range_action sp (StandardLinearRegularExtensionR8.special_injective F n p) act
        (StandardLinearRegularExtensionR8.special_conjugation F n p)) chi (fun b=>b.property.1))
    (lower_invariant_transport NN BB lower beta hbeta)
    (by simpa only [VirtualCentralizer.pullbackIrr_field] using hfields)
    (SkewLeviOriginalContractionTransportR9.signed_contraction NN BB C X ell action ee lower chi beta shift hcomparison)
    hBrauer

end Feit.SourceMixedOriginalCommonCoverR9.Linear

namespace Feit.SourceMixedOriginalCommonCoverR9.Unitary

local instance overFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3 FiniteFieldFixedMatricesR3
open SourceOptionalWordMatrixR8 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
local instance finiteSpecial : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
variable [Algebra (ZMod p) K]
variable (f : ℕ) (hq : Nat.card F=p^f)
open SourceUnitaryFixedReindexR6

variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)

local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e W
local notation "MM" => SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e W
local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p
local notation "sp" => StandardUnitaryRegularExtensionR8.special F K hquad n p
local notation "actG" => StandardUnitaryRegularMatrixR8.regularGAction F K hquad n p
local notation "s" => SourceUnitaryLangDescentR6.sourcePoint F L d n lam hn hLang K hquad e

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3≤n) (chi : Irr (standardSU F K hquad n))
  (hgraphE : SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)∈StandardUnitaryStabilizerImageR7.image F K hquad n chi)
local notation "r0" => Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)
variable (k : ℕ)
variable (c1 : fixedTorus (inverseFrobenius F L) 1)
  (hc1 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (inverseFrobenius F L) d n lam x)
  (c2 : fixedTorus (inverseFrobenius F L) 1)
  (hc2 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "a" => (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f : Ext)
local notation "t" => (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f : Ext)
local notation "B0" => SourceUnitaryRegularWordCoverR8.B0 F L d n lam hn hLang K hquad e W p a t
local notation "pi" => UnitaryRegularRightArithmeticR8.fieldProjection F K hquad n p f
local notation "right" => UnitaryRegularRightArithmeticR8.rightHom F K hquad n p
local notation "field" => UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f

local notation "act" => StandardUnitaryRegularExtensionR8.action F K hquad n p
local notation "BB" => SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e W p chi a t

local notation "Q" => (SourceUnitaryMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi : Subgroup (UnitaryPreferredFieldQuotientR8.FieldGroup F K hquad p f))
local notation "J1" => SourceUnitaryMixedRegularFieldImageR8.B1 F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi

local notation "r" => Nat.card Q
local notation "B00" => SourceUnitaryB00AlgebraicActionR8.subgroup F L p d n lam hn hLang K hquad e f W c2 hc2
local notation "Kact" => SourceB00SchemeActionR8.Unitary.action F L p d n lam hn hLang K hquad e f W c2 hc2 hq
local notation "Uact" => SourceUnitaryB00StrictSchemeR8.strictAction F L p d n lam hn hLang K hquad e f hq z hgraph c2 hc2
local notation "ui" => SourceUnitaryB00StrictSchemeR8.inclusion F L d n lam hn hLang z hgraph
local notation "psiOf" => StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e
local notation "Fscheme" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1


local notation "H" => (J1).subgroupOf BB

local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "eta0" => StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq
local notation "phi" => (act).comp (BB).subtype
local notation "KH" => SourceMixedQuotientSchemeR8.Unitary.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)


local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) (W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm)
local notation "UH" => SourceMixedQuotientSchemeR8.Unitary.strictAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)



local notation "NN" => (sp).range
local instance specialNormal : (NN).Normal :=
  EmbeddedNormalFiberCoordinatesR8.range_normal sp act
    (StandardUnitaryRegularExtensionR8.special_conjugation F K hquad n p)
local notation "eta" => SourceMixedFiberCoordinatesR8.Unitary.embedding (F:=F) (L:=L) (p:=p) (n:=n) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e)
local notation "WF" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "hC" => SourceMixedFiberCoordinatesR8.Unitary.centralizer_le_B (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (K:=K) (hquad:=hquad) (e:=e) (hKL:=hKL) (hn3:=hn3)


local notation "ee" => EmbeddedNormalFiberCoordinatesR8.rangeEquiv sp (StandardUnitaryRegularExtensionR8.special_injective F K hquad n p)


open ClassicalCompactSupportInterfaceR8
open VirtualFiberProduct FiniteBimoduleContractionR8
local notation "lower" => SourceMixedFixedCompactSupportR8.Unitary.lowerEquiv (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)

local notation "lower0" => SkewLeviOriginalContractionTransportR9.lowerEquiv NN BB lower
local notation "AA0" => SkewLeviFiberCoverRestrictionR9.cover NN BB
local notation "NN0" => SkewLeviFiberCoverRestrictionR9.normal NN BB
local notation "BB0" => SkewLeviFiberCoverRestrictionR9.lower NN BB
local notation "eCoverN" => SkewLeviFiberCoverRestrictionR9.normalEquiv NN BB
local notation "eCoverM" => SkewLeviFiberCoverRestrictionR9.lowerIntersectionEquiv NN BB
local notation "hCC0" => SkewLeviFiberCoverRestrictionR9.centralizer_le_lower NN BB hC
local notation "chiCover" => VirtualFiberProduct.pullbackIrr eCoverN (VirtualFiberProduct.pullbackIrr (ee).symm chi)

theorem original_finite_common_cover
    (C : PublishedCompactSupport L p) (X : Geometry L) (ell : CoefficientPrime p)
    (action : OddDualityFiberGeometryR2.Ambient NN BB →* Aut X.obj)
    (hdiag : ∀ c : VirtualDiagonalCentralizer.centralizer NN,
      action (VirtualDiagonalCentralizer.diagonalInclusion NN BB hC c)=1)
    (shift : ℕ) (beta : Irr MM) (hInt : IntegerTraceInput C)
    (hproper : NN ⊓ BB < NN)
    (hbeta : ∀b : BB,∀m : MM,beta ((lower).symm
      (CoprimeMultiplicitySourceGeometryR2.intersectionAction NN BB b (lower m)))=beta m)
    (hfields : chi.field ≤ beta.field)
    (hcomparison : FiniteBimoduleContractionR8.contract
      (fun x : (standardSU F K hquad n) × MM => eulerTrace C X ell action
        (OddDualityFiberGeometryR2.normalInclusion NN BB (ee x.1,lower x.2)))
      (beta : MM → ℂ)=fun n => (-1:ℂ)^shift*chi n)
    (hBrauer : ∀ (GG : Type) [Group GG] [Finite GG],BrauerRealisationInput GG) :
    ∃ (Z : Type) (cZ : CommGroup Z) (fZ : Finite Z),
      letI : CommGroup Z := cZ
      letI : Finite Z := fZ
      ∃ α : NormalizedCentralCocycle (AA0 ⧸ NN0) Z,
        Function.Surjective (CentralCocycleExtension.projection NN0 α) ∧
        Function.Injective (CentralCocycleExtension.normalInclusion NN0 α) ∧
        (∀ n : NN0, CentralCocycleExtension.projection NN0 α (CentralCocycleExtension.normalInclusion NN0 α n) = (n : AA0)) ∧
        CentralCocycleExtension.lower NN0 α BB0 = (BB0).comap (CentralCocycleExtension.projection NN0 α) ∧
        CentralCocycleExtension.normal NN0 α ⊔ CentralCocycleExtension.lower NN0 α BB0 = ⊤ ∧
        CentralCocycleExtension.normal NN0 α ⊓ CentralCocycleExtension.lower NN0 α BB0 = ((BB0).subgroupOf NN0).map (CentralCocycleExtension.normalInclusion NN0 α) ∧
        CentralCocycleExtension.normal NN0 α ⊓ CentralCocycleExtension.lower NN0 α BB0 < CentralCocycleExtension.normal NN0 α ∧
        (CentralCocycleExtension.projection NN0 α).ker ≤ Subgroup.center (CentralCocycleExtension.Extension NN0 α) ∧
        Subgroup.centralizer (CentralCocycleExtension.normal NN0 α : Set (CentralCocycleExtension.Extension NN0 α)) =
          (Subgroup.centralizer (NN0 : Set AA0)).comap (CentralCocycleExtension.projection NN0 α) ∧
        Subgroup.centralizer (CentralCocycleExtension.normal NN0 α : Set (CentralCocycleExtension.Extension NN0 α)) ≤ CentralCocycleExtension.lower NN0 α BB0 ∧
        ∃ X : Irr (CentralCocycleExtension.Extension NN0 α), ∃ Y : Irr (CentralCocycleExtension.lower NN0 α BB0),
          (∀ n : NN0, X (CentralCocycleExtension.normalInclusion NN0 α n) = chiCover n) ∧
          (∀ m : (NN0).subgroupOf BB0, Y (CentralCocycleExtension.lowerNormalInclusion NN0 α BB0 m) = (VirtualFiberProduct.pullbackIrr eCoverM (VirtualFiberProduct.pullbackIrr (lower0).symm beta)) m) ∧
          (∀ c : Subgroup.centralizer (CentralCocycleExtension.normal NN0 α : Set (CentralCocycleExtension.Extension NN0 α)),
            X c.val / X 1 =
              Y ⟨c.val, CentralCocycleExtension.centralizer_normal_le_lower NN0 α BB0 hCC0 c.property⟩ / Y 1) ∧
          (∀ σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
            FixesFieldInCyclotomicClosure ((VirtualFiberProduct.pullbackIrr eCoverM (VirtualFiberProduct.pullbackIrr (lower0).symm beta))).field σ →
            ∃ tau : (CentralCocycleExtension.Extension NN0 α ⧸ CentralCocycleExtension.normal NN0 α) →* ℂˣ,
              Irr.galoisConjugate (hBrauer (CentralCocycleExtension.Extension NN0 α)) σ X =
                X.twist (tau.comp (QuotientGroup.mk' (CentralCocycleExtension.normal NN0 α))) ∧
              Irr.galoisConjugate (hBrauer (CentralCocycleExtension.lower NN0 α BB0)) σ Y =
                Y.twist (tau.comp ((QuotientGroup.mk' (CentralCocycleExtension.normal NN0 α)).comp (CentralCocycleExtension.lower NN0 α BB0).subtype))) := by
  exact SkewLeviGeneratedCoverEndpointR9.exists_finite_central_cover
    C X ell NN BB hC action hdiag shift
    (VirtualFiberProduct.pullbackIrr (ee).symm chi)
    (VirtualFiberProduct.pullbackIrr (lower0).symm beta)
    (Fact.out : p.Prime) hInt hproper
    (invariant_transport NN BB ee act
      (EmbeddedNormalFiberCoordinatesR8.range_action sp (StandardUnitaryRegularExtensionR8.special_injective F K hquad n p) act
        (StandardUnitaryRegularExtensionR8.special_conjugation F K hquad n p)) chi (fun b=>b.property.1))
    (lower_invariant_transport NN BB lower beta hbeta)
    (by simpa only [VirtualCentralizer.pullbackIrr_field] using hfields)
    (SkewLeviOriginalContractionTransportR9.signed_contraction NN BB C X ell action ee lower chi beta shift hcomparison)
    hBrauer

end Feit.SourceMixedOriginalCommonCoverR9.Unitary
