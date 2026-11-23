import Feit.SourceMixedSkewPeriodR8
import Feit.SpecialLinearSkewProductImageR8
import Feit.SourceSelectedLeviImageR8
import Feit.ConstantSkewSpecialLinearLangR8

/-! Native geometric guards for the actual selected smaller-field generator.
The SAME x, lower factor l, optional graph bit, original conjugator, quotient
power and product length occur in every conclusion. No reducedness input
is imported or applied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Feit.SourceMixedConstantLangGuardsR8
open ConstantSkewSpecialLinearLangR8
local instance overFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (L : Type) [Field L] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (w : I → ℤ)
  (k : ℕ) (b : Bool) (e : Equiv.Perm I)
  (Y C0 : Matrix.GeneralLinearGroup I L) (q : ℕ) (sigma : Aut (ambient L I))

/-- Concrete image, head and period conclusions, without any reducedness assertion. -/
def Conditions : Prop :=
  ∃ u1 : Aut (radical L I w b e 1),
    radicalInclusion L I p w k b e Y C0 1 ≫ sigma.inv =
      u1.inv ≫ radicalInclusion L I p w k b e Y C0 1 ∧
    ((constantInclusion L I p w k b e Y C0 q ≫
      skewWord L I p k b e Y q sigma).hom.hom.left).ker =
      (imageInclusion L I p w k b e Y C0 q sigma).hom.hom.left.ker ∧
    ((leviInclusion L I w C0 q ≫ skewWord L I p k b e Y q sigma).hom.hom.left).ker =
      (leviInclusion L I w C0 q).hom.hom.left.ker ∧
    ∃ m t0 : ℕ, 0<m ∧ 0<t0 ∧
      (skewWord L I p k b e Y q sigma)^m=productPower L I p q t0
/-- Transport the exact positive product power across the literal length equality. -/
theorem period_transfer (r : ℕ) (hlen : r=q+1) (m t0 : ℕ)
    (hp : (SkewGroupSchemeFixedR8.skewEnd (ambient L I) sigma
      (End.of (correctedWord L I p k b e Y)) r)^m =
      SkewEndomorphismNaturalityR8.productMap (SpecialLinearPolynomialSchemeR8.power L I p t0) r) :
    (skewWord L I p k b e Y q sigma)^m = productPower L I p q t0 := by
  subst r
  simpa only [skewWord, productPower, HomogeneousQuotientProductNaturalityR8.groupMap,
    SkewEndomorphismNaturalityR8.productMap, ambientFactors,
    CyclicEndomorphismFixedR8.product, End.of, id_eq] using hp

end Feit.SourceMixedConstantLangGuardsR8

namespace Feit.SourceMixedConstantLangGuardsR8.Linear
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
local notation "KH" => SourceMixedQuotientSchemeR8.Linear.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)



local notation "WF" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang

include hq hKL hPerfect hSimple hn3 in
theorem exists_actual_constant_guards (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi)) :
    ∃(x : BB) (l : LL) (b : Bool),
      x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r) ∧
      x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r) ∧
      0<r ∧ 0<f/r ∧ (f/r)*r=f ∧
      orderOf (QuotientGroup.mk' H x)=r ∧
      Subgroup.zpowers (QuotientGroup.mk' H x)=⊤ ∧
      (End.of (psiOf x.val.left b (f/r)))^r=
        Fscheme ≫ (KH (CyclicQuotientActionExtension.powerElement H x)).hom ∧
      (KH (CyclicQuotientActionExtension.powerElement H x)).hom ≫ psiOf x.val.left b (f/r)=
        psiOf x.val.left b (f/r) ≫ (KH (CyclicQuotientActionExtension.powerElement H x)).hom ∧
      ∃q : ℕ, r=q+1 ∧
        SourceMixedConstantLangGuardsR8.Conditions L (Fin n) p WF (f/r) b 1
          (unitEmbedding (algebraMap F L) x.val.left) C0 q (KH (CyclicQuotientActionExtension.powerElement H x)) := by
  obtain ⟨x,l,b,heq,hw,hr,hpos,hstep,ho,hgen,hpower,hcomm,hperiod⟩ :=
    SourceMixedSkewPeriodR8.Linear.exists_positive_product_period (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (hKL:=hKL) (hn3:=hn3) hk
  let q := r-1
  have hq1 : r=q+1 := by dsimp [q]; omega
  refine ⟨x,l,b,heq,hw,hr,hpos,hstep,ho,hgen,hpower,hcomm,q,hq1,?_⟩
  let ss := CyclicQuotientActionExtension.powerElement H x
  let Y := unitEmbedding (algebraMap F L) x.val.left
  let sigma0 := SourceMixedQuotientSchemeR8.Linear.strictAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) ss
  have hsigma0 := SourceMixedQuotientSchemeR8.Linear.strict_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) ss
  refine ⟨SpecialLinearSkewProductImageR8.firstImageAutomorphism
    L (Fin n) p WF (f/r) b 1 Y C0 (KH ss) sigma0 hsigma0 hcomm,
    SpecialLinearSkewProductImageR8.head_square
      L (Fin n) p WF (f/r) b 1 Y C0 (KH ss) sigma0 hsigma0 hcomm, ?_, ?_, ?_⟩
  · exact SpecialLinearSkewProductImageR8.image_kernel
      L (Fin n) p WF (f/r) b 1 Y C0 q (KH ss)
  · exact SourceSelectedLeviImageR8.Linear.selected_product_image (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (hKL:=hKL) (hn3:=hn3) hk x l b heq q
  · obtain ⟨m,t0,hm,ht,hp⟩ := hperiod
    refine ⟨m,t0,hm,ht,?_⟩
    exact SourceMixedConstantLangGuardsR8.period_transfer
      (L:=L) (I:=Fin n) (p:=p) (k:=f/r) (b:=b) (e:=1) (Y:=Y)
      (q:=q) (sigma:=KH ss) r hq1 m t0 hp

end Feit.SourceMixedConstantLangGuardsR8.Linear

namespace Feit.SourceMixedConstantLangGuardsR8.Unitary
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
local notation "KH" => SourceMixedQuotientSchemeR8.Unitary.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)



local notation "WF" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang

include hq hKL hPerfect hSimple hn3 hgraphE in
theorem exists_actual_constant_guards (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    ∃(x : BB) (l : LL) (b : Bool),
      x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r) ∧
      x.val=StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) (f/r) ∧
      0<r ∧ 0<f/r ∧ (f/r)*r=f ∧
      orderOf (QuotientGroup.mk' H x)=r ∧
      Subgroup.zpowers (QuotientGroup.mk' H x)=⊤ ∧
      (End.of (psiOf x.val.left b (f/r)))^r=
        Fscheme ≫ (KH (CyclicQuotientActionExtension.powerElement H x)).hom ∧
      (KH (CyclicQuotientActionExtension.powerElement H x)).hom ≫ psiOf x.val.left b (f/r)=
        psiOf x.val.left b (f/r) ≫ (KH (CyclicQuotientActionExtension.powerElement H x)).hom ∧
      ∃q : ℕ, r=q+1 ∧
        SourceMixedConstantLangGuardsR8.Conditions L (Fin n) p WF (f/r) b 1
          (unitEmbedding e.toRingHom x.val.left.val) C0 q (KH (CyclicQuotientActionExtension.powerElement H x)) := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  obtain ⟨x,l,b,heq,hw,hr,hpos,hstep,ho,hgen,hpower,hcomm,hperiod⟩ :=
    SourceMixedSkewPeriodR8.Unitary.exists_positive_product_period (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) (hKL:=hKL) (hn3:=hn3) (hgraphE:=hgraphE) hk
  let q := r-1
  have hq1 : r=q+1 := by dsimp [q]; omega
  refine ⟨x,l,b,heq,hw,hr,hpos,hstep,ho,hgen,hpower,hcomm,q,hq1,?_⟩
  let ss := CyclicQuotientActionExtension.powerElement H x
  let Y := unitEmbedding e.toRingHom x.val.left.val
  let sigma0 := SourceMixedQuotientSchemeR8.Unitary.strictAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) ss
  have hsigma0 := SourceMixedQuotientSchemeR8.Unitary.strict_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) ss
  refine ⟨SpecialLinearSkewProductImageR8.firstImageAutomorphism
    L (Fin n) p WF (f/r) b 1 Y C0 (KH ss) sigma0 hsigma0 hcomm,
    SpecialLinearSkewProductImageR8.head_square
      L (Fin n) p WF (f/r) b 1 Y C0 (KH ss) sigma0 hsigma0 hcomm, ?_, ?_, ?_⟩
  · exact SpecialLinearSkewProductImageR8.image_kernel
      L (Fin n) p WF (f/r) b 1 Y C0 q (KH ss)
  · exact SourceSelectedLeviImageR8.Unitary.selected_product_image (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) (hKL:=hKL) (hn3:=hn3) (hgraphE:=hgraphE) hk x l b heq q
  · obtain ⟨m,t0,hm,ht,hp⟩ := hperiod
    refine ⟨m,t0,hm,ht,?_⟩
    exact SourceMixedConstantLangGuardsR8.period_transfer
      (L:=L) (I:=Fin n) (p:=p) (k:=f/r) (b:=b) (e:=1) (Y:=Y)
      (q:=q) (sigma:=KH ss) r hq1 m t0 hp

end Feit.SourceMixedConstantLangGuardsR8.Unitary
