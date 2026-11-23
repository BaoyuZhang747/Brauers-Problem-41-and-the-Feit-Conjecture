import Feit.SourceMixedFiberSchemeR8
import Feit.EmbeddedNormalFiberCoordinatesR8
import Feit.HomogeneousSkewFiberSchemeIdentitiesR8

/-! Original special-group coordinates for the actual source fibre.
The embedding, normal inner action and full scalar centralizer are derived
from the same original regular extension and scheme action. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Feit.SourceMixedFiberCoordinatesR8.Linear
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

variable (k : ℕ) (c1 : fixedTorus (scalarFrobenius F L) 1)
  (hc1 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)
  (c2 : fixedTorus (scalarFrobenius F L) 1)
  (hc2 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "a" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang
local notation "t" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang
local notation "B0" => SourceLinearRegularWordCoverR8.B0 F L d n lam hn hLang W p a t
local notation "pi" => StandardLinearRegularPreferredR8.fieldProjection F n p
local notation "right" => StandardLinearRegularPreferredR8.right F n p
local notation "field" => MonoidHom.snd (Multiplicative (ZMod 2)) (F≃ₐ[ZMod p]F)

local notation "act" => StandardLinearRegularExtensionR8.action F n p
variable (chi : Irr (SpecialLinearGroup (Fin n) F))
local notation "BB" => SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang W p chi a t

local notation "H" => (SourceLinearMixedRegularFieldImageR8.B1 F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi).subgroupOf BB
local notation "inc" => SourceMixedQuotientSchemeR8.Linear.intoB00 (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "KH" => SourceMixedQuotientSchemeR8.Linear.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)

variable (f : ℕ) (hq : Nat.card F=p^f)

local notation "NN" => (sp).range
local instance specialNormal : (NN).Normal :=
  EmbeddedNormalFiberCoordinatesR8.range_normal sp act
    (StandardLinearRegularExtensionR8.special_conjugation F n p)
local notation "ee" => EmbeddedNormalFiberCoordinatesR8.rangeEquiv sp
  (StandardLinearRegularExtensionR8.special_injective F n p)
local notation "eta0" => StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq
local notation "FS" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1

def embedding : NN →* (AlgebraicSchemeActionR8.base L ⟶ (G).X) :=
  (eta0).comp (ee).symm.toMonoidHom

local notation "eta" => embedding (F:=F) (L:=L) (n:=n) (p:=p) (f:=f) (hq:=hq)

theorem embedding_special (g : SpecialLinearGroup (Fin n) F) :
    eta ((ee) g)=eta0 g := by
  change eta0 ((ee).symm ((ee) g))=eta0 g
  rw [MulEquiv.symm_apply_apply]

theorem embedding_conjugation (x : Ext) (g : NN) :
    eta (conjugationAction NN x g)=eta0 (act x ((ee).symm g)) := by
  change eta0 ((ee).symm (conjugationAction NN x g))=_
  congr 1
  apply (ee).injective
  rw [MulEquiv.apply_symm_apply]
  exact (congrArg (conjugationAction NN x) ((ee).apply_symm_apply g)).symm.trans
    (EmbeddedNormalFiberCoordinatesR8.range_action sp
    (StandardLinearRegularExtensionR8.special_injective F n p) act
    (StandardLinearRegularExtensionR8.special_conjugation F n p) x ((ee).symm g)).symm

theorem embedding_fixed (g : NN) : eta g ≫ (FS).hom.hom=eta g :=
  StandardSpecialSchemeCoordinatesR8.Linear.embedding_fixed F L n p f hq ((ee).symm g)

theorem subgroup_point (v : H) (g : NN) :
    eta g ≫ (KH v).hom.hom.hom=eta (SkewLeviFiberProduct.action NN BB v g) := by
  apply Eq.trans ?_ (embedding_conjugation (F:=F) (L:=L) (p:=p) (n:=n) (f:=f) (hq:=hq) v.val.val g).symm
  change eta0 ((ee).symm g) ≫ (KH v).hom.hom.hom=_
  rw [StandardSpecialSchemeCoordinatesR8.Linear.embedding_point,
    StandardSpecialSchemeCoordinatesR8.Linear.embedding_point,
    ←AlgebraicSchemeBasePointsR8.pointEquiv_natural]
  exact congrArg (AlgebraicSchemeBasePointsR8.pointEquiv L G)
    (StandardKernelSchemeFinitePointsR8.Linear.finite_point F L n p
      (SourceLinearB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang W c2 hc2 (inc v)) ((ee).symm g))

theorem generator_point (x : BB) (b : Bool) (q : ℕ)
    (hw : x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) q) (g : NN) :
    eta g ≫ (StandardRegularPrimeSchemeR8.Linear.morphism F L n p x.val.left b q).hom.hom=
      eta (SkewLeviFiberProduct.action NN BB x g) := by
  apply Eq.trans ?_ (embedding_conjugation (F:=F) (L:=L) (p:=p) (n:=n) (f:=f) (hq:=hq) x.val g).symm
  change eta0 ((ee).symm g) ≫ _=_
  have hh := StandardSpecialSchemeCoordinatesR8.Linear.prime_point F L n p f hq x.val.left b q ((ee).symm g)
  rw [←hw] at hh
  exact hh

local notation "hNH" => SourceMixedFiberSchemeR8.Linear.special_intersection_le F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi

theorem normal_inner (m : (NN ⊓ BB : Subgroup Ext)) :
    (KH (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH NN BB H hNH m)).hom.hom.hom=
      SchemeGroupTranslationsR8.translate L G
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN NN BB m))
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN NN BB m)) := by
  let g := (ee).symm ⟨m.val,m.property.1⟩
  have hg : sp g=m.val := MonoidHom.apply_ofInjective_symm
    (StandardLinearRegularExtensionR8.special_injective F n p) ⟨m.val,m.property.1⟩
  have hb : sp g∈BB := hg.symm ▸ (show m.val∈BB from m.property.2)
  have he : HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH NN BB H hNH m=
      SourceMixedFiberSchemeR8.Linear.specialIntoH F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi g hb := by
    apply Subtype.ext
    apply Subtype.ext
    exact hg.symm
  rw [he]
  exact SourceMixedFiberSchemeR8.Linear.special_translation F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi f hq g hb

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n)

include hKL hn3 in
theorem centralizer_eq_scalars : VirtualDiagonalCentralizer.centralizer NN=
    StandardLinearRegularExtensionR8.scalars F n p := by
  rw [←StandardLinearRegularExtensionR8.action_kernel F n p hKL hn3]
  change Subgroup.centralizer ((sp).range : Set Ext)=(act).ker
  exact RegularSemilinearCoverR8.centralizer_special
    SpecialLinearGroup.toGL (RegularGroupConjugationR7.Linear.action F n)
    (StandardLinearRegularActionR8.productAction F (Fin n) p)
    (StandardLinearGraphFieldOuterR7.productAction F (Fin n) p)
    (RegularGroupConjugationR7.Linear.inclusion_injective F n)
    (RegularGroupConjugationR7.Linear.action_square F n)
    (StandardLinearRegularActionR8.square F (Fin n) p)

include hKL hn3 in
theorem centralizer_le_B : VirtualDiagonalCentralizer.centralizer NN≤BB := by
  rw [centralizer_eq_scalars (F:=F) (n:=n) (p:=p) hKL hn3]
  exact SourceLinearRegularCentralizerR8.scalars_le_B F L d n lam hn hLang W p hKL hn3 chi a t

include hKL hn3 in
theorem centralizer_zero (m : (VirtualDiagonalCentralizer.centralizer NN ⊓ BB : Subgroup Ext)) :
    KH (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH
      (VirtualDiagonalCentralizer.centralizer NN) BB H
      (SourceMixedFiberSchemeR8.Linear.centralizer_intersection_le F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi hKL hn3) m)=1 := by
  exact SourceMixedFiberSchemeR8.Linear.centralizer_action F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi hKL hn3 _ m.property.1

end Feit.SourceMixedFiberCoordinatesR8.Linear

namespace Feit.SourceMixedFiberCoordinatesR8.Unitary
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

variable (k : ℕ) (c1 : fixedTorus (inverseFrobenius F L) 1)
  (hc1 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (inverseFrobenius F L) d n lam x)
  (c2 : fixedTorus (inverseFrobenius F L) 1)
  (hc2 : ∀x,weight L (inverseFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "a" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f
local notation "t" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f
local notation "B0" => SourceUnitaryRegularWordCoverR8.B0 F L d n lam hn hLang K hquad e W p a t
local notation "pi" => UnitaryRegularRightArithmeticR8.fieldProjection F K hquad n p f
local notation "right" => UnitaryRegularRightArithmeticR8.rightHom F K hquad n p
local notation "field" => UnitaryPreferredFieldQuotientR8.quotientMap F K hquad p f

local notation "act" => StandardUnitaryRegularExtensionR8.action F K hquad n p
variable (chi : Irr (standardSU F K hquad n))
local notation "BB" => SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e W p chi a t

local notation "H" => (SourceUnitaryMixedRegularFieldImageR8.B1 F L p d n lam hn hLang K hquad e f z hgraph k c1 hc1 c2 hc2 chi).subgroupOf BB
local notation "inc" => SourceMixedQuotientSchemeR8.Unitary.intoB00 (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "KH" => SourceMixedQuotientSchemeR8.Unitary.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)

local notation "NN" => (sp).range
local instance specialNormal : (NN).Normal :=
  EmbeddedNormalFiberCoordinatesR8.range_normal sp act
    (StandardUnitaryRegularExtensionR8.special_conjugation F K hquad n p)
local notation "ee" => EmbeddedNormalFiberCoordinatesR8.rangeEquiv sp
  (StandardUnitaryRegularExtensionR8.special_injective F K hquad n p)
local notation "eta0" => StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq
local notation "FS" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1

def embedding : NN →* (AlgebraicSchemeActionR8.base L ⟶ (G).X) :=
  (eta0).comp (ee).symm.toMonoidHom

local notation "eta" => embedding (F:=F) (L:=L) (n:=n) (p:=p) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e)

theorem embedding_special (g : standardSU F K hquad n) :
    eta ((ee) g)=eta0 g := by
  change eta0 ((ee).symm ((ee) g))=eta0 g
  rw [MulEquiv.symm_apply_apply]

theorem embedding_conjugation (x : Ext) (g : NN) :
    eta (conjugationAction NN x g)=eta0 (act x ((ee).symm g)) := by
  change eta0 ((ee).symm (conjugationAction NN x g))=_
  congr 1
  apply (ee).injective
  rw [MulEquiv.apply_symm_apply]
  exact (congrArg (conjugationAction NN x) ((ee).apply_symm_apply g)).symm.trans
    (EmbeddedNormalFiberCoordinatesR8.range_action sp
    (StandardUnitaryRegularExtensionR8.special_injective F K hquad n p) act
    (StandardUnitaryRegularExtensionR8.special_conjugation F K hquad n p) x ((ee).symm g)).symm

theorem embedding_fixed (g : NN) : eta g ≫ (FS).hom.hom=eta g :=
  StandardSpecialSchemeCoordinatesR8.Unitary.embedding_fixed F K L hquad e n p f hq ((ee).symm g)

theorem subgroup_point (v : H) (g : NN) :
    eta g ≫ (KH v).hom.hom.hom=eta (SkewLeviFiberProduct.action NN BB v g) := by
  apply Eq.trans ?_ (embedding_conjugation (F:=F) (L:=L) (p:=p) (n:=n) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) v.val.val g).symm
  change eta0 ((ee).symm g) ≫ (KH v).hom.hom.hom=_
  rw [StandardSpecialSchemeCoordinatesR8.Unitary.embedding_point,
    StandardSpecialSchemeCoordinatesR8.Unitary.embedding_point,
    ←AlgebraicSchemeBasePointsR8.pointEquiv_natural]
  exact congrArg (AlgebraicSchemeBasePointsR8.pointEquiv L G)
    (StandardKernelSchemeFinitePointsR8.Unitary.finite_point F K L hquad n p e f hq
      (SourceUnitaryB00AlgebraicActionR8.kernelInclusion F L p d n lam hn hLang K hquad e f W c2 hc2 hq (inc v)) ((ee).symm g))

theorem generator_point (x : BB) (b : Bool) (q : ℕ)
    (hw : x.val=StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) q) (g : NN) :
    eta g ≫ (StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e x.val.left b q).hom.hom=
      eta (SkewLeviFiberProduct.action NN BB x g) := by
  apply Eq.trans ?_ (embedding_conjugation (F:=F) (L:=L) (p:=p) (n:=n) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x.val g).symm
  change eta0 ((ee).symm g) ≫ _=_
  have hh := StandardSpecialSchemeCoordinatesR8.Unitary.prime_point F K L hquad e n p f hq x.val.left b q ((ee).symm g)
  rw [←hw] at hh
  exact hh

local notation "hNH" => SourceMixedFiberSchemeR8.Unitary.special_intersection_le F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi

theorem normal_inner (m : (NN ⊓ BB : Subgroup Ext)) :
    (KH (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH NN BB H hNH m)).hom.hom.hom=
      SchemeGroupTranslationsR8.translate L G
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN NN BB m))
        (eta (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionToN NN BB m)) := by
  let g := (ee).symm ⟨m.val,m.property.1⟩
  have hg : sp g=m.val := MonoidHom.apply_ofInjective_symm
    (StandardUnitaryRegularExtensionR8.special_injective F K hquad n p) ⟨m.val,m.property.1⟩
  have hb : sp g∈BB := hg.symm ▸ (show m.val∈BB from m.property.2)
  have he : HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH NN BB H hNH m=
      SourceMixedFiberSchemeR8.Unitary.specialIntoH F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi g hb := by
    apply Subtype.ext
    apply Subtype.ext
    exact hg.symm
  rw [he]
  exact SourceMixedFiberSchemeR8.Unitary.special_translation F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi g hb

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad n)]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3≤n)

include hKL hn3 in
theorem centralizer_eq_scalars : VirtualDiagonalCentralizer.centralizer NN=
    StandardUnitaryRegularExtensionR8.scalars F K hquad n p := by
  rw [←StandardUnitaryRegularExtensionR8.action_kernel F K hquad n p hKL hn3]
  change Subgroup.centralizer ((sp).range : Set Ext)=(act).ker
  exact RegularSemilinearCoverR8.centralizer_special
    (toGU F K hquad n) (RegularGroupConjugationR7.Unitary.action F K hquad n)
    (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    (StandardUnitaryRegularActionR8.specialAction F K hquad n p)
    (RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n)
    (RegularGroupConjugationR7.Unitary.action_square F K hquad n)
    (StandardUnitaryRegularActionR8.square F K hquad n p)

include hKL hn3 in
theorem centralizer_le_B : VirtualDiagonalCentralizer.centralizer NN≤BB := by
  rw [centralizer_eq_scalars (F:=F) (n:=n) (p:=p) (K:=K) (hquad:=hquad) hKL hn3]
  exact SourceUnitaryRegularCentralizerR8.scalars_le_B F L d n lam hn hLang K hquad e W p hKL hn3 chi a t

include hKL hn3 in
theorem centralizer_zero (m : (VirtualDiagonalCentralizer.centralizer NN ⊓ BB : Subgroup Ext)) :
    KH (HomogeneousSkewFiberSchemeIdentitiesR8.intersectionIntoH
      (VirtualDiagonalCentralizer.centralizer NN) BB H
      (SourceMixedFiberSchemeR8.Unitary.centralizer_intersection_le F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi hKL hn3) m)=1 := by
  exact SourceMixedFiberSchemeR8.Unitary.centralizer_action F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi hKL hn3 _ m.property.1

end Feit.SourceMixedFiberCoordinatesR8.Unitary
