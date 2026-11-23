import Feit.SourceMixedPrimeGeneratorSchemeR8

/-! The actual smaller character-field generator supplies the nonsplit
B00 action and its polynomial intertwining, with the SAME power element
and full scalar kernel. No separate normalization or lift is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace Feit.SourceMixedPrimeSkewR8.Linear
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


theorem normalizes (x : BB) : x.val∈Subgroup.normalizer (B00 : Set Ext) := by
  have hh := SourceLinearMixedRegularFieldKernelR8.field_normalizes F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 ⟨x.val,x.property.2⟩
  rw [←SourcePrimeSkewSchemeR8.Linear.subgroup_eq_old F L p d n lam hn hLang z hgraph c2 hc2] at hh
  exact hh

def conjugateAction (x : BB) : MulAut B00 :=
  (B00).normalizerMonoidHom ⟨x.val,normalizes (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) x⟩

theorem conjugateAction_val (x : BB) (v : B00) :
    (conjugateAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) x v).val=x.val*v.val*x.val⁻¹ := rfl

theorem intertwines (x : BB) (b : Bool)
    (hw : x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r)) (v : B00) :
    (Kact v).hom ≫ psiOf x.val.left b (f/r)=
      psiOf x.val.left b (f/r) ≫ (Kact (conjugateAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) x v)).hom := by
  have hh := StandardRegularPrimeIntertwiningR8.Linear.intertwines_kernel F L n p x.val.left b (f/r) (SourceLinearB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang W c2 hc2 v)
  have hc : StandardRegularPrimeIntertwiningR8.Linear.conjugateKernel F n p x.val.left b (f/r) (SourceLinearB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang W c2 hc2 v)=
      SourceLinearB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang W c2 hc2 (conjugateAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) x v) := by
    apply Subtype.ext
    change StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r)*v.val*
      (StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r))⁻¹=x.val*v.val*x.val⁻¹
    rw [←hw]
  rw [hc] at hh
  exact hh

include hq in
theorem exists_skew_generator (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi)) :
    ∃x : BB,∃l : LL,∃b : Bool,
      x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r) ∧
      x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r) ∧
      0<f/r ∧ (f/r)*r=f ∧
      Subgroup.zpowers (pi x.val)=Q ∧ orderOf (pi x.val)=r ∧ x.val^r∈J1 ∧
      ∃ss : B00,ss.val=x.val^r ∧
        (End.of (psiOf x.val.left b (f/r)))^r=Fscheme ≫ (Kact ss).hom ∧
        ui ≫ (Kact ss).hom=(Uact ss).hom ≫ ui ∧
        psiOf x.val.left b (f/r) ≫ Fscheme=Fscheme ≫ psiOf x.val.left b (f/r) ∧
        ∃alpha : MulAut B00,alpha^r=MulAut.conj ss ∧ alpha ss=ss ∧
          (∀v : B00,(Kact v).hom ≫ psiOf x.val.left b (f/r)=
            psiOf x.val.left b (f/r) ≫ (Kact (alpha v)).hom) ∧
          psiOf x.val.left b (f/r) ≫ (Kact ss).hom=(Kact ss).hom ≫ psiOf x.val.left b (f/r) := by
  obtain ⟨x,l,b,heq,hw,hpos,hstep,hgen,ho,hpow,ss,hss,hpower,hu,hF⟩ :=
    SourceMixedPrimeGeneratorSchemeR8.Linear.exists_scheme_generator
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (z:=z) (hgraph:=hgraph) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq)
      (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) hk
  let alpha := conjugateAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) x
  have hp : alpha^r=MulAut.conj ss := by
    change ((B00).normalizerMonoidHom ⟨x.val,normalizes (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) x⟩)^r=_
    rw [←map_pow]
    apply MulEquiv.ext
    intro v
    apply Subtype.ext
    change x.val^r*v.val*(x.val^r)⁻¹=ss.val*v.val*ss.val⁻¹
    rw [hss]
  have hs : alpha ss=ss := by
    apply Subtype.ext
    change x.val*ss.val*x.val⁻¹=ss.val
    rw [hss,←pow_succ',pow_succ,mul_inv_cancel_right]
  have hi : ∀v : B00,(Kact v).hom ≫ psiOf x.val.left b (f/r)=
      psiOf x.val.left b (f/r) ≫ (Kact (alpha v)).hom :=
    intertwines (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) x b hw
  refine ⟨x,l,b,heq,hw,hpos,hstep,hgen,ho,hpow,ss,hss,hpower,hu,hF,alpha,hp,hs,hi,?_⟩
  have hh := hi ss
  rw [hs] at hh
  exact hh.symm

end Feit.SourceMixedPrimeSkewR8.Linear

namespace Feit.SourceMixedPrimeSkewR8.Unitary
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


include hq in
theorem normalizes (x : BB) : x.val∈Subgroup.normalizer (B00 : Set Ext) := by
  have hh := SourceUnitaryMixedRegularFieldKernelR8.field_normalizes F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 ⟨x.val,x.property.2⟩
  rw [←SourcePrimeSkewSchemeR8.Unitary.subgroup_eq_old F L p d n lam hn hLang K hquad e f z hgraph c2 hc2] at hh
  exact hh

def conjugateAction (x : BB) : MulAut B00 :=
  (B00).normalizerMonoidHom ⟨x.val,normalizes (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x⟩

theorem conjugateAction_val (x : BB) (v : B00) :
    (conjugateAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x v).val=x.val*v.val*x.val⁻¹ := rfl

theorem intertwines (x : BB) (b : Bool)
    (hw : x.val=StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) (f/r)) (v : B00) :
    (Kact v).hom ≫ psiOf x.val.left b (f/r)=
      psiOf x.val.left b (f/r) ≫ (Kact (conjugateAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x v)).hom := by
  have hh := StandardRegularPrimeIntertwiningR8.Unitary.intertwines_kernel F K L hquad n p e f hq x.val.left b (f/r) (SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f W c2 hc2 hq v)
  have hc : StandardRegularPrimeIntertwiningR8.Unitary.conjugateKernel F K hquad n p f x.val.left b (f/r) (SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f W c2 hc2 hq v)=
      SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f W c2 hc2 hq (conjugateAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x v) := by
    apply Subtype.ext
    change StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) (f/r)*v.val*
      (StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) (f/r))⁻¹=x.val*v.val*x.val⁻¹
    rw [←hw]
  rw [hc] at hh
  exact hh

include hq hKL hPerfect hSimple hn3 hgraphE in
theorem exists_skew_generator (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) :
    ∃x : BB,∃l : LL,∃b : Bool,
      x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r) ∧
      x.val=StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) (f/r) ∧
      0<f/r ∧ (f/r)*r=f ∧
      Subgroup.zpowers (pi x.val)=Q ∧ orderOf (pi x.val)=r ∧ x.val^r∈J1 ∧
      ∃ss : B00,ss.val=x.val^r ∧
        (End.of (psiOf x.val.left b (f/r)))^r=Fscheme ≫ (Kact ss).hom ∧
        ui ≫ (Kact ss).hom=(Uact ss).hom ≫ ui ∧
        psiOf x.val.left b (f/r) ≫ Fscheme=Fscheme ≫ psiOf x.val.left b (f/r) ∧
        ∃alpha : MulAut B00,alpha^r=MulAut.conj ss ∧ alpha ss=ss ∧
          (∀v : B00,(Kact v).hom ≫ psiOf x.val.left b (f/r)=
            psiOf x.val.left b (f/r) ≫ (Kact (alpha v)).hom) ∧
          psiOf x.val.left b (f/r) ≫ (Kact ss).hom=(Kact ss).hom ≫ psiOf x.val.left b (f/r) := by
  obtain ⟨x,l,b,heq,hw,hpos,hstep,hgen,ho,hpow,ss,hss,hpower,hu,hF⟩ :=
    SourceMixedPrimeGeneratorSchemeR8.Unitary.exists_scheme_generator
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (z:=z) (hgraph:=hgraph) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq)
      (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (hgraphE:=hgraphE) hk
  let alpha := conjugateAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x
  have hp : alpha^r=MulAut.conj ss := by
    change ((B00).normalizerMonoidHom ⟨x.val,normalizes (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x⟩)^r=_
    rw [←map_pow]
    apply MulEquiv.ext
    intro v
    apply Subtype.ext
    change x.val^r*v.val*(x.val^r)⁻¹=ss.val*v.val*ss.val⁻¹
    rw [hss]
  have hs : alpha ss=ss := by
    apply Subtype.ext
    change x.val*ss.val*x.val⁻¹=ss.val
    rw [hss,←pow_succ',pow_succ,mul_inv_cancel_right]
  have hi : ∀v : B00,(Kact v).hom ≫ psiOf x.val.left b (f/r)=
      psiOf x.val.left b (f/r) ≫ (Kact (alpha v)).hom :=
    intertwines (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x b hw
  refine ⟨x,l,b,heq,hw,hpos,hstep,hgen,ho,hpow,ss,hss,hpower,hu,hF,alpha,hp,hs,hi,?_⟩
  have hh := hi ss
  rw [hs] at hh
  exact hh.symm

end Feit.SourceMixedPrimeSkewR8.Unitary
