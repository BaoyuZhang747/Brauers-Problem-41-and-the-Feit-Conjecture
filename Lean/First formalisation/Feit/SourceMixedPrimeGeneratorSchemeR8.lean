import Feit.SourceLinearMixedOriginalFieldOrderR8
import Feit.SourceUnitaryMixedOriginalFieldOrderR8
import Feit.StandardRegularMixedWordR8
import Feit.SourcePrimeSkewSchemeR8

/-! The actual smaller character-field image chooses one literal mixed
regular generator. Its full left matrix defines the polynomial scheme word;
the residual power is the SAME element of B1 inside B00. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace Feit.SourceMixedPrimeGeneratorSchemeR8.Linear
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

include hq in
theorem exists_normalized_generator (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi)) :
    ∃x : BB,∃l : LL,∃b : Bool,
      x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r) ∧
      x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r) ∧
      0<f/r ∧ (f/r)*r=f ∧
      Subgroup.zpowers (pi x.val)=Q ∧ orderOf (pi x.val)=r ∧ x.val^r∈J1 := by
  obtain ⟨x,l,e0,he,heq,hpi,hgen,ho,hpow⟩ := SourceLinearMixedOriginalFieldOrderR8.original_mixed_generator F L p d n lam hn hLang z hgraph hKL hn3 f hq chi k c1 hc1 c2 hc2 hk
  have him := SourceLinearMixedOriginalFieldOrderR8.smaller_image F L p d n lam hn hLang z hgraph hKL hn3 f hq chi k c1 hc1 c2 hc2 hk
  have hd : r0∣f := by
    have hh := Subgroup.card_subgroup_dvd_card E0
    have hcard : Nat.card (F≃ₐ[ZMod p]F)=f :=
      (IsGalois.card_aut_eq_finrank (ZMod p) F).trans (StandardLinearNoGraphArithmeticR7.prime_degree F p f hq)
    simpa only [hcard] using hh
  have hs := StandardRegularMixedWordR8.smaller_step f r0 r k hd him.1 hk
  have hp : 0<f/r := by
    have hf : 0<f := by
      have hcard : 1<Nat.card F := Finite.one_lt_card
      by_contra h
      have hz : f=0 := by omega
      rw [hq,hz,pow_zero] at hcard
      omega
    exact Nat.div_pos (Nat.le_of_dvd hf (dvd_trans him.1 hd)) Nat.card_pos
  have hw : x.val=StandardLinearRegularWordR8.word F n p x.val.left e0 (f/r) := by
    have hh := StandardRegularMixedWordR8.Linear.mixed_word F n p l.val (t).left (a).left e0 k (r0/r)
    change reg l.val*t^e0*a^(r0/r)=StandardLinearRegularWordR8.word F n p
      (reg l.val*t^e0*a^(r0/r)).left e0 (k*(r0/r)) at hh
    rw [←heq,hs.1] at hh
    exact hh
  have hecases : e0=0 ∨ e0=1 := by omega
  rcases hecases with rfl|rfl
  · exact ⟨x,l,false,heq,hw,hp,by simpa only [hs.1] using hs.2,hgen,ho,hpow⟩
  · exact ⟨x,l,true,heq,hw,hp,by simpa only [hs.1] using hs.2,hgen,ho,hpow⟩

include hq in
theorem exists_scheme_generator (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi)) :
    ∃x : BB,∃l : LL,∃b : Bool,
      x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r) ∧
      x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r) ∧
      0<f/r ∧ (f/r)*r=f ∧
      Subgroup.zpowers (pi x.val)=Q ∧ orderOf (pi x.val)=r ∧ x.val^r∈J1 ∧
      ∃ss : B00,ss.val=x.val^r ∧
        (End.of (psiOf x.val.left b (f/r)))^r=Fscheme ≫ (Kact ss).hom ∧
        ui ≫ (Kact ss).hom=(Uact ss).hom ≫ ui ∧
        psiOf x.val.left b (f/r) ≫ Fscheme=Fscheme ≫ psiOf x.val.left b (f/r) := by
  obtain ⟨x,l,b,heq,hw,hpos,hstep,hgen,ho,hpow⟩ :=
    exists_normalized_generator (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn)
      (hLang:=hLang) (z:=z) (hgraph:=hgraph) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq)
      (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) hk
  have hmem : x.val^r∈B00 := by
    rw [SourcePrimeSkewSchemeR8.Linear.subgroup_eq_old F L p d n lam hn hLang z hgraph c2 hc2]
    exact hpow.2
  let ss : B00 := ⟨x.val^r,hmem⟩
  have hsigma : Kact ss=SpecialLinearPrimePowerDefectR8.sigma L (Fin n) p (f/r) r b false (unitEmbedding (algebraMap F L) x.val.left) := by
    change StandardKernelSchemeActionR8.Linear.action F L n p (SourceLinearB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang W c2 hc2 ss)=_
    have hh : SourceLinearB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang W c2 hc2 ss=StandardLinearPrimePowerKernelR8.powerElement F n p f hq x.val.left b (f/r) r hstep := by
      apply Subtype.ext
      exact congrArg (fun v : Ext=>v^r) hw
    rw [hh]
    exact StandardLinearPrimePowerKernelR8.action_powerElement F L n p f hq x.val.left b (f/r) r hstep
  refine ⟨x,l,b,heq,hw,hpos,hstep,hgen,ho,hpow,ss,rfl,?_,?_,?_⟩
  · rw [hsigma]
    exact SpecialLinearPrimePowerDefectR8.power_eq_F_sigma L (Fin n) p (f/r) r f hstep b false (unitEmbedding (algebraMap F L) x.val.left)
  · exact SourceLinearB00StrictSchemeR8.strictAction_square F L p d n lam hn hLang z hgraph c2 hc2 ss
  · exact StandardRegularPrimeFrobeniusR8.Linear.commutes_F F L n p f hq x.val.left b (f/r)

end Feit.SourceMixedPrimeGeneratorSchemeR8.Linear

namespace Feit.SourceMixedPrimeGeneratorSchemeR8.Unitary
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

include hq hKL hPerfect hSimple hn3 hgraphE in
theorem exists_normalized_generator (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) :
    ∃x : BB,∃l : LL,∃b : Bool,
      x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r) ∧
      x.val=StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) (f/r) ∧
      0<f/r ∧ (f/r)*r=f ∧
      Subgroup.zpowers (pi x.val)=Q ∧ orderOf (pi x.val)=r ∧ x.val^r∈J1 := by
  obtain ⟨x,l,e0,he,heq,hpi,hgen,ho,hpow⟩ := SourceUnitaryMixedOriginalFieldOrderR8.original_mixed_generator F L p d n lam hn hLang K hquad e f hq z hgraph hKL hn3 chi hgraphE k c1 hc1 c2 hc2 hk
  have him := SourceUnitaryMixedOriginalFieldOrderR8.smaller_image F L p d n lam hn hLang K hquad e f hq z hgraph hKL hn3 chi hgraphE k c1 hc1 c2 hc2 hk
  have hd : r0∣f := (StandardUnitaryGraphPresentArithmeticR7.pureGraph_arithmetic F K hquad n p hKL hn3 f hq chi hgraphE).2.1
  have hs := StandardRegularMixedWordR8.smaller_step f r0 r k hd him.1 hk
  have hp : 0<f/r := by
    letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
    have hf : 0<f := by
      have hcard : 1<Nat.card F := Finite.one_lt_card
      by_contra h
      have hz : f=0 := by omega
      rw [hq,hz,pow_zero] at hcard
      omega
    exact Nat.div_pos (Nat.le_of_dvd hf (dvd_trans him.1 hd)) Nat.card_pos
  have hw : x.val=StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f e0 (f/r) := by
    have hh := StandardRegularMixedWordR8.Unitary.mixed_word F K hquad n p f l.val (t).left (a).left e0 k (r0/r)
    change reg l.val*t^e0*a^(r0/r)=StandardUnitaryRegularWordR8.word F K hquad n p
      (reg l.val*t^e0*a^(r0/r)).left f e0 (k*(r0/r)) at hh
    rw [←heq,hs.1] at hh
    exact hh
  have hecases : e0=0 ∨ e0=1 := by omega
  rcases hecases with rfl|rfl
  · exact ⟨x,l,false,heq,hw,hp,by simpa only [hs.1] using hs.2,hgen,ho,hpow⟩
  · exact ⟨x,l,true,heq,hw,hp,by simpa only [hs.1] using hs.2,hgen,ho,hpow⟩

include hq hKL hPerfect hSimple hn3 hgraphE in
theorem exists_scheme_generator (hk : k=f/Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraphE)) :
    ∃x : BB,∃l : LL,∃b : Bool,
      x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r) ∧
      x.val=StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) (f/r) ∧
      0<f/r ∧ (f/r)*r=f ∧
      Subgroup.zpowers (pi x.val)=Q ∧ orderOf (pi x.val)=r ∧ x.val^r∈J1 ∧
      ∃ss : B00,ss.val=x.val^r ∧
        (End.of (psiOf x.val.left b (f/r)))^r=Fscheme ≫ (Kact ss).hom ∧
        ui ≫ (Kact ss).hom=(Uact ss).hom ≫ ui ∧
        psiOf x.val.left b (f/r) ≫ Fscheme=Fscheme ≫ psiOf x.val.left b (f/r) := by
  obtain ⟨x,l,b,heq,hw,hpos,hstep,hgen,ho,hpow⟩ :=
    exists_normalized_generator (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn)
      (hLang:=hLang) (z:=z) (hgraph:=hgraph) (hKL:=hKL) (hn3:=hn3) (f:=f) (hq:=hq)
      (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (hgraphE:=hgraphE) hk
  have hmem : x.val^r∈B00 := by
    rw [SourcePrimeSkewSchemeR8.Unitary.subgroup_eq_old F L p d n lam hn hLang K hquad e f z hgraph c2 hc2]
    exact hpow.2
  let ss : B00 := ⟨x.val^r,hmem⟩
  have hsigma : Kact ss=SpecialLinearPrimePowerDefectR8.sigma L (Fin n) p (f/r) r b true (unitEmbedding e.toRingHom (x.val.left).val) := by
    change StandardKernelSchemeActionR8.Unitary.action F K L hquad n p f hq e.toRingHom (SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f W c2 hc2 hq ss)=_
    have hh : SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f W c2 hc2 hq ss=StandardUnitaryPrimePowerKernelR8.powerElement F K hquad n p f hq x.val.left b (f/r) r hstep := by
      apply Subtype.ext
      exact congrArg (fun v : Ext=>v^r) hw
    rw [hh]
    exact StandardUnitaryPrimePowerKernelR8.action_powerElement F K L hquad n p e f hq x.val.left b (f/r) r hstep
  refine ⟨x,l,b,heq,hw,hpos,hstep,hgen,ho,hpow,ss,rfl,?_,?_,?_⟩
  · rw [hsigma]
    exact SpecialLinearPrimePowerDefectR8.power_eq_F_sigma L (Fin n) p (f/r) r f hstep b true (unitEmbedding e.toRingHom (x.val.left).val)
  · exact SourceUnitaryB00StrictSchemeR8.strictAction_square F L p d n lam hn hLang K hquad e f hq z hgraph c2 hc2 ss
  · exact StandardRegularPrimeFrobeniusR8.Unitary.commutes_F F K L hquad n p f hq e x.val.left b (f/r)

end Feit.SourceMixedPrimeGeneratorSchemeR8.Unitary
