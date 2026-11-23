import Feit.SourceLeviSkewAssemblyR9
import Feit.SourceSelectedLeviImageR8
import Feit.SourceLeviSchemeFixedPointsR8
import Feit.SourceMixedOriginalSkewPointsR8
import Feit.StandardSpecialSkewFixedPointsR8

/-! Lower fixed-group identification for a previously chosen original
mixed generator. The supplied upper power equality is the literal one
already derived for that same x by the original quotient/period theorem.
Its lower power and commutation are reflected through the actual closed
inclusion. No second generator or lower comparison is chosen. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace Feit.SourceChosenLeviSkewFixedPointsR8.Linear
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
local notation "eta" => StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq
local notation "phi" => (act).comp (BB).subtype
local notation "KH" => SourceMixedQuotientSchemeR8.Linear.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)


local notation "hW" => SourceLinearCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "WF" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "M" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) WF
local notation "j" => SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n) WF C0
local notation "FM" => SourceLeviFrobeniusSchemeR8.Linear.lowerF F L d n lam hn hLang p f hq W hW
local notation "e0" => SourceLeviSchemeFixedPointsR8.Linear.originalEquiv F L d n lam hn hLang p f hq W hW
local notation "KM" => SourceSelectedLeviImageR8.Linear.lowerAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "psiM" => SourceSelectedLeviImageR8.Linear.lowerWord (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3)

include hq hKL hPerfect hSimple hn3 in
theorem chosen_fixed_group (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi)) (x : BB) (l : LL) (b : Bool)
    (heq : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r))
    (hw : x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r)) (m : ℕ) :
    ∀(hpower : (End.of (psiOf x.val.left b (f/r)))^(m+1)=
      Fscheme ≫ (KH (CyclicQuotientActionExtension.powerElement H x)).hom),
      (psiM l b)^(m+1)=FM ≫ (KM (CyclicQuotientActionExtension.powerElement H x)).hom ∧
      (KM (CyclicQuotientActionExtension.powerElement H x)).hom ≫ psiM l b=
        psiM l b ≫ (KM (CyclicQuotientActionExtension.powerElement H x)).hom ∧
      ∃eM : MM ≃* GroupSchemeFixedPointActionR8.fixedPoints L
        (HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (m+1))
          (fun _=>M) (fun _=>M) (HomogeneousQuotientSkewWordR8.predecessor m)
          (HomogeneousQuotientSkewWordR8.ambientStep L m M
            (KM (CyclicQuotientActionExtension.powerElement H x)) (psiM l b))),
        (∀g,(eM g).val=HomogeneousSkewLangTranslationR8.pointTuple L m M (psiM l b) (e0 g).val) ∧
        (∀q,(e0 (eM.symm q)).val=
          GroupSchemeProductNormalizerR8.pointProjection L (Fin (m+1)) (fun _=>M) 0 q.val) ∧
        (∀g,(eM g).val ≫ (SkewEndomorphismNaturalityR8.productMap j (m+1)).hom.hom=
          (StandardSpecialSkewFixedPointsR8.Linear.originalEquiv F L n p f hq m
            (KH (CyclicQuotientActionExtension.powerElement H x))
            (End.of (psiOf x.val.left b (f/r))) hpower g.val).val) := by
  intro hpower
  letI : Mono j:=SpecialLinearLeviRestrictionR8.inclusion_mono L (Fin n) WF C0
  have hp : j ≫ psiOf x.val.left b (f/r)=psiM l b ≫ j :=
    (SourceSelectedLeviImageR8.Linear.selected_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (hKL:=hKL) (hn3:=hn3) hk x l b heq).symm
  have hs := SourceSelectedLeviImageR8.Linear.lowerAction_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
    (CyclicQuotientActionExtension.powerElement H x)
  have hF := (SourceLeviFrobeniusSchemeR8.Linear.lowerF_square F L d n lam hn hLang p f hq W hW).symm
  have hfixed : conjugationAction H x
      (CyclicQuotientActionExtension.powerElement H x)=CyclicQuotientActionExtension.powerElement H x := by
    apply Subtype.ext
    change x*x^orderOf (QuotientGroup.mk' H x)*x⁻¹=x^orderOf (QuotientGroup.mk' H x)
    rw [←pow_succ',pow_succ,mul_inv_cancel_right]
  have hcomm := SourceMixedQuotientSchemeR8.Linear.intertwines (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) x b hw
    (CyclicQuotientActionExtension.powerElement H x)
  rw [hfixed] at hcomm
  obtain ⟨hpowerM,hcommM,eM,hval,hinv,hinc⟩ :=
    SourceLeviSkewAssemblyR9.assemble L (SpecialLinearGroup (Fin n) F) MM M G j
      (KM (CyclicQuotientActionExtension.powerElement H x))
      (KH (CyclicQuotientActionExtension.powerElement H x)) (psiM l b) FM
      (End.of (psiOf x.val.left b (f/r))) Fscheme hs hp hF m hpower hcomm
      e0 eta (MM).subtype
      (SourceLeviSchemeFixedPointsR8.Linear.originalEquiv_inclusion F L d n lam hn hLang p f hq W hW)
  refine ⟨hpowerM,hcommM,eM,hval,hinv,?_⟩
  intro g
  rw [StandardSpecialSkewFixedPointsR8.Linear.originalEquiv_val]
  exact hinc g

end Feit.SourceChosenLeviSkewFixedPointsR8.Linear

namespace Feit.SourceChosenLeviSkewFixedPointsR8.Unitary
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
local notation "eta" => StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq
local notation "phi" => (act).comp (BB).subtype
local notation "KH" => SourceMixedQuotientSchemeR8.Unitary.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)


local notation "hW" => SourceUnitaryCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "WF" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "M" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) WF
local notation "j" => SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n) WF C0
local notation "FM" => SourceLeviFrobeniusSchemeR8.Unitary.lowerF F L d n lam hn hLang p f hq W hW
local notation "e0" => SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv F L d n lam hn hLang p f hq W hW K hquad e
local notation "KM" => SourceSelectedLeviImageR8.Unitary.lowerAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)
local notation "psiM" => SourceSelectedLeviImageR8.Unitary.lowerWord (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) (hgraphE:=hgraphE)

include hq hKL hPerfect hSimple hn3 hgraphE in
theorem chosen_fixed_group (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) (x : BB) (l : LL) (b : Bool)
    (heq : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r))
    (hw : x.val=StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) (f/r)) (m : ℕ) :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    ∀(hpower : (End.of (psiOf x.val.left b (f/r)))^(m+1)=
      Fscheme ≫ (KH (CyclicQuotientActionExtension.powerElement H x)).hom),
      (psiM l b)^(m+1)=FM ≫ (KM (CyclicQuotientActionExtension.powerElement H x)).hom ∧
      (KM (CyclicQuotientActionExtension.powerElement H x)).hom ≫ psiM l b=
        psiM l b ≫ (KM (CyclicQuotientActionExtension.powerElement H x)).hom ∧
      ∃eM : MM ≃* GroupSchemeFixedPointActionR8.fixedPoints L
        (HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (m+1))
          (fun _=>M) (fun _=>M) (HomogeneousQuotientSkewWordR8.predecessor m)
          (HomogeneousQuotientSkewWordR8.ambientStep L m M
            (KM (CyclicQuotientActionExtension.powerElement H x)) (psiM l b))),
        (∀g,(eM g).val=HomogeneousSkewLangTranslationR8.pointTuple L m M (psiM l b) (e0 g).val) ∧
        (∀q,(e0 (eM.symm q)).val=
          GroupSchemeProductNormalizerR8.pointProjection L (Fin (m+1)) (fun _=>M) 0 q.val) ∧
        (∀g,(eM g).val ≫ (SkewEndomorphismNaturalityR8.productMap j (m+1)).hom.hom=
          (StandardSpecialSkewFixedPointsR8.Unitary.originalEquiv F K L hquad e n p f hq m
            (KH (CyclicQuotientActionExtension.powerElement H x))
            (End.of (psiOf x.val.left b (f/r))) hpower g.val).val) := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  intro hpower
  letI : Mono j:=SpecialLinearLeviRestrictionR8.inclusion_mono L (Fin n) WF C0
  have hp : j ≫ psiOf x.val.left b (f/r)=psiM l b ≫ j :=
    (SourceSelectedLeviImageR8.Unitary.selected_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) (hKL:=hKL) (hn3:=hn3) (hgraphE:=hgraphE) hk x l b heq).symm
  have hs := SourceSelectedLeviImageR8.Unitary.lowerAction_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)
    (CyclicQuotientActionExtension.powerElement H x)
  have hF := (SourceLeviFrobeniusSchemeR8.Unitary.lowerF_square F L d n lam hn hLang p f hq W hW).symm
  have hfixed : conjugationAction H x
      (CyclicQuotientActionExtension.powerElement H x)=CyclicQuotientActionExtension.powerElement H x := by
    apply Subtype.ext
    change x*x^orderOf (QuotientGroup.mk' H x)*x⁻¹=x^orderOf (QuotientGroup.mk' H x)
    rw [←pow_succ',pow_succ,mul_inv_cancel_right]
  have hcomm := SourceMixedQuotientSchemeR8.Unitary.intertwines (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x b hw
    (CyclicQuotientActionExtension.powerElement H x)
  rw [hfixed] at hcomm
  obtain ⟨hpowerM,hcommM,eM,hval,hinv,hinc⟩ :=
    SourceLeviSkewAssemblyR9.assemble L (standardSU F K hquad n) MM M G j
      (KM (CyclicQuotientActionExtension.powerElement H x))
      (KH (CyclicQuotientActionExtension.powerElement H x)) (psiM l b) FM
      (End.of (psiOf x.val.left b (f/r))) Fscheme hs hp hF m hpower hcomm
      e0 eta (MM).subtype
      (SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv_inclusion F L d n lam hn hLang p f hq W hW K hquad e)
  refine ⟨hpowerM,hcommM,eM,hval,hinv,?_⟩
  intro g
  rw [StandardSpecialSkewFixedPointsR8.Unitary.originalEquiv_val]
  exact hinc g

end Feit.SourceChosenLeviSkewFixedPointsR8.Unitary

