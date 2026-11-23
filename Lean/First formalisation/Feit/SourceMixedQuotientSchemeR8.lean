import Feit.SourceMixedPrimeSkewR8
import Feit.SourceMixedQuotientGeneratorR8
import Feit.StandardKernelSchemeFinitePointsR8

/-! The actual original character group B and its literal normal subgroup
B1 supply the nonsplit categorical data. The same mixed word, full left
matrix, quotient order, and retained power element are used throughout. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace Feit.SourceMixedQuotientSchemeR8.Linear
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

def intoB00 : H →* B00 where
  toFun v := ⟨v.val.val,by
    rw [SourcePrimeSkewSchemeR8.Linear.subgroup_eq_old F L p d n lam hn hLang z hgraph c2 hc2]
    exact v.property.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

local notation "inc" => intoB00 (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)

def action := (Kact).comp inc

def strictAction := (Uact).comp inc

local notation "KH" => action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "UH" => strictAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)

theorem strict_square (v : H) : ui ≫ (KH v).hom=(UH v).hom ≫ ui := by
  exact SourceLinearB00StrictSchemeR8.strictAction_square F L p d n lam hn hLang z hgraph c2 hc2 (inc v)

theorem conjugation_square (x : BB) (v : H) :
    inc (conjugationAction H x v)=
      SourceMixedPrimeSkewR8.Linear.conjugateAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) x (inc v) := by
  apply Subtype.ext
  rfl

theorem intertwines (x : BB) (b : Bool)
    (hw : x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r)) (v : H) :
    (KH v).hom ≫ psiOf x.val.left b (f/r)=
      psiOf x.val.left b (f/r) ≫ (KH (conjugationAction H x v)).hom := by
  have hh := SourceMixedPrimeSkewR8.Linear.intertwines (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) x b hw (inc v)
  rw [←conjugation_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) x v] at hh
  exact hh

include hq in
theorem exists_actual_quotient_data (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi)) :
    ∃x : BB,∃l : LL,∃b : Bool,
      x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r) ∧
      x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r) ∧
      0<f/r ∧ (f/r)*r=f ∧
      orderOf (QuotientGroup.mk' H x)=r ∧
      Subgroup.zpowers (QuotientGroup.mk' H x)=⊤ ∧
      (End.of (psiOf x.val.left b (f/r)))^r=
        Fscheme ≫ (KH (CyclicQuotientActionExtension.powerElement H x)).hom ∧
      psiOf x.val.left b (f/r) ≫ Fscheme=Fscheme ≫ psiOf x.val.left b (f/r) ∧
      (∀v : H,(KH v).hom ≫ psiOf x.val.left b (f/r)=
        psiOf x.val.left b (f/r) ≫ (KH (conjugationAction H x v)).hom) := by
  obtain ⟨x,l,b,heq,hw,hpos,hstep,hgen,ho,hpow,ss,hss,hpower,hu,hF⟩ :=
    SourceMixedPrimeGeneratorSchemeR8.Linear.exists_scheme_generator (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq) hk
  have he : inc (CyclicQuotientActionExtension.powerElement H x)=ss := by
    apply Subtype.ext
    exact (SourceMixedQuotientGeneratorR8.Linear.powerElement_value F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi x ho).trans hss.symm
  refine ⟨x,l,b,heq,hw,hpos,hstep,?_,?_,?_,hF,?_⟩
  · exact (SourceMixedQuotientGeneratorR8.Linear.quotient_order F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi x).trans ho
  · exact SourceMixedQuotientGeneratorR8.Linear.quotient_generates F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi x hgen
  · change (End.of (psiOf x.val.left b (f/r)))^r=Fscheme ≫ (Kact (inc (CyclicQuotientActionExtension.powerElement H x))).hom
    rw [he]
    exact hpower
  · exact intertwines (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) x b hw

theorem subgroup_finite_point (v : H) (g : SpecialLinearGroup (Fin n) F) :
    StandardRegularPrimeSchemeR8.Linear.originalPoint F L n g ≫ (KH v).hom.hom.hom=
      StandardRegularPrimeSchemeR8.Linear.originalPoint F L n ((act) v.val.val g) := by
  exact StandardKernelSchemeFinitePointsR8.Linear.finite_point F L n p (SourceLinearB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang W c2 hc2 (inc v)) g

theorem generator_finite_point (x : BB) (b : Bool)
    (hw : x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r)) (g : SpecialLinearGroup (Fin n) F) :
    StandardRegularPrimeSchemeR8.Linear.originalPoint F L n g ≫ (psiOf x.val.left b (f/r)).hom.hom=
      StandardRegularPrimeSchemeR8.Linear.originalPoint F L n ((act) x.val g) := by
  have hh := StandardRegularPrimeSchemeR8.Linear.finite_point F L n p x.val.left b (f/r) g
  rw [←hw] at hh
  exact hh

end Feit.SourceMixedQuotientSchemeR8.Linear

namespace Feit.SourceMixedQuotientSchemeR8.Unitary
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
def intoB00 : H →* B00 where
  toFun v := ⟨v.val.val,by
    rw [SourcePrimeSkewSchemeR8.Unitary.subgroup_eq_old F L p d n lam hn hLang K hquad e f z hgraph c2 hc2]
    exact v.property.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

local notation "inc" => intoB00 (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f)

def action := (Kact).comp inc

def strictAction := (Uact).comp inc

local notation "KH" => action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)
local notation "UH" => strictAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)

theorem strict_square (v : H) : ui ≫ (KH v).hom=(UH v).hom ≫ ui := by
  exact SourceUnitaryB00StrictSchemeR8.strictAction_square F L p d n lam hn hLang K hquad e f hq z hgraph c2 hc2 (inc v)

theorem conjugation_square (x : BB) (v : H) :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    inc (conjugationAction H x v)=
      SourceMixedPrimeSkewR8.Unitary.conjugateAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x (inc v) := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  apply Subtype.ext
  rfl

theorem intertwines (x : BB) (b : Bool)
    (hw : x.val=StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) (f/r)) (v : H) :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    (KH v).hom ≫ psiOf x.val.left b (f/r)=
      psiOf x.val.left b (f/r) ≫ (KH (conjugationAction H x v)).hom := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  have hh := SourceMixedPrimeSkewR8.Unitary.intertwines (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)  x b hw (inc v)
  rw [←conjugation_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x v] at hh
  exact hh

include hq hKL hPerfect hSimple hn3 hgraphE in
theorem exists_actual_quotient_data (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    ∃x : BB,∃l : LL,∃b : Bool,
      x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r) ∧
      x.val=StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) (f/r) ∧
      0<f/r ∧ (f/r)*r=f ∧
      orderOf (QuotientGroup.mk' H x)=r ∧
      Subgroup.zpowers (QuotientGroup.mk' H x)=⊤ ∧
      (End.of (psiOf x.val.left b (f/r)))^r=
        Fscheme ≫ (KH (CyclicQuotientActionExtension.powerElement H x)).hom ∧
      psiOf x.val.left b (f/r) ≫ Fscheme=Fscheme ≫ psiOf x.val.left b (f/r) ∧
      (∀v : H,(KH v).hom ≫ psiOf x.val.left b (f/r)=
        psiOf x.val.left b (f/r) ≫ (KH (conjugationAction H x v)).hom) := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  obtain ⟨x,l,b,heq,hw,hpos,hstep,hgen,ho,hpow,ss,hss,hpower,hu,hF⟩ :=
    SourceMixedPrimeGeneratorSchemeR8.Unitary.exists_scheme_generator (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) (hKL:=hKL) (hn3:=hn3) (hgraphE:=hgraphE) hk
  have he : inc (CyclicQuotientActionExtension.powerElement H x)=ss := by
    apply Subtype.ext
    exact (SourceMixedQuotientGeneratorR8.Unitary.powerElement_value F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi x ho).trans hss.symm
  refine ⟨x,l,b,heq,hw,hpos,hstep,?_,?_,?_,hF,?_⟩
  · exact (SourceMixedQuotientGeneratorR8.Unitary.quotient_order F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi x).trans ho
  · exact SourceMixedQuotientGeneratorR8.Unitary.quotient_generates F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi x hgen
  · change (End.of (psiOf x.val.left b (f/r)))^r=Fscheme ≫ (Kact (inc (CyclicQuotientActionExtension.powerElement H x))).hom
    rw [he]
    exact hpower
  · exact intertwines (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)  x b hw

theorem subgroup_finite_point (v : H) (g : standardSU F K hquad n) :
    StandardRegularPrimeSchemeR8.Unitary.originalPoint F K L hquad n e g ≫ (KH v).hom.hom.hom=
      StandardRegularPrimeSchemeR8.Unitary.originalPoint F K L hquad n e ((act) v.val.val g) := by
  exact StandardKernelSchemeFinitePointsR8.Unitary.finite_point F K L hquad n p e f hq (SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f W c2 hc2 hq (inc v)) g

include hq in
theorem generator_finite_point (x : BB) (b : Bool)
    (hw : x.val=StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) (f/r)) (g : standardSU F K hquad n) :
    StandardRegularPrimeSchemeR8.Unitary.originalPoint F K L hquad n e g ≫ (psiOf x.val.left b (f/r)).hom.hom=
      StandardRegularPrimeSchemeR8.Unitary.originalPoint F K L hquad n e ((act) x.val g) := by
  have hh := StandardRegularPrimeSchemeR8.Unitary.finite_point F K L hquad n p e f hq x.val.left b (f/r) g
  rw [←hw] at hh
  exact hh

end Feit.SourceMixedQuotientSchemeR8.Unitary
