import Feit.VaryingSkewSpecialLinearLangR8
import Feit.SourceMixedFiberSchemeR8
import Feit.SourceLinearMixedRegularIntersectionR8
import Feit.SourceUnitaryMixedRegularIntersectionR8
import Feit.HomogeneousLangFiberProductActionR8

/-! The varying Lang action on the SAME original special group and rational
lower subgroup. The original lower embedding gives membership in the actual
character cover; its known strict action and literal inner translation derive
U0 normalization. All later image normalizers are constructed upstream.
The supplied original generator and its actual power identity are retained;
no new generator, image-action or cohomological comparison is chosen. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Feit.SourceMixedVaryingLangR8.Linear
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

local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance
local notation "WF" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "eta0" => StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq
local notation "UH" => SourceMixedQuotientSchemeR8.Linear.strictAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "FS" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1

private theorem special_mem_cover (m : MM) : sp m.val∈BB :=
  (SourceLinearMixedRegularIntersectionR8.B_special_preimage F L p d n lam hn hLang z hgraph false k c1 hc1 true 0 c2 hc2 chi).symm.le m.property

def lowerRestriction (m : MM) : Aut (SpecialLinearSkewStrictFamilyR8.group L (Fin n) WF false 1 0) :=
  UH (SourceMixedFiberSchemeR8.Linear.specialIntoH F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi m.val (special_mem_cover (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) m))
local notation "lowerAct" => lowerRestriction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)

/-- The original lower subgroup normalizes U0 as actual scheme morphisms. -/
theorem lower_normalizes (q : ℕ) (b : Bool) (Y : GeneralLinearGroup (Fin n) L) (m : MM) :
    HomogeneousQuotientTranslationsR8.Normalizes L
      (i:=SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF q b 1 Y C0 0)
      (eta0 m.val) (lowerAct m).hom := by
  let h := SourceMixedFiberSchemeR8.Linear.specialIntoH F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi m.val (special_mem_cover (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) m)
  have hs : ∀u : H,
      SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF q b 1 Y C0 0 ≫ (KH u).hom =
        (UH u).hom ≫ SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF q b 1 Y C0 0 := by
    intro u
    exact SourceLinearB00StrictSchemeR8.strictAction_square F L p d n lam hn hLang z hgraph c2 hc2 (inc u)
  exact HomogeneousLangFiberProductActionR8.normalizes_of_inner L eta0 KH
    (fun u=>UH u) hs m.val h (SourceMixedFiberSchemeR8.Linear.special_translation F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi f hq m.val (special_mem_cover (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) m))

variable (x : SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) p chi (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang) (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang)) (b : Bool) (q m : ℕ)
local notation "Y" => unitEmbedding (algebraMap F L) x.val.left
def powerSymmetry : Aut (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)) := KH (CyclicQuotientActionExtension.powerElement H x)
local notation "sig" => powerSymmetry (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) x
variable (hpower : (End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p q b 1
  (unitEmbedding (algebraMap F L) x.val.left)))^(m+1)=
  SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1 ≫
    (powerSymmetry (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) x).hom)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
def locus : Over (Spec (CommRingCat.of L)) :=
  VaryingSkewSpecialLinearLangR8.locus L (Fin n) p WF q b 1 Y C0 f false 1 m sig hpower hQuotient
local notation "X" => locus (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) x b q m hpower hQuotient
local notation "Qv" => VaryingSkewSpecialLinearLangR8.sourceQuotient L (Fin n) p WF q b 1 Y C0 m hQuotient
local notation "proj" => VaryingSkewSpecialLinearLangR8.toQuotient L (Fin n) p WF q b 1 Y C0 f false 1 m sig hpower hQuotient
local notation "tuple" => VaryingSkewSpecialLinearLangR8.tuple L (Fin n) p q b 1 Y m
local notation "lowerNorm" => lower_normalizes (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) q b Y

/-- Action of the original special group times the SAME rational lower group. -/
def action : (SpecialLinearGroup (Fin n) F × MM) →* Aut X :=
  VaryingSkewSpecialLinearLangR8.action L (Fin n) p WF q b 1 Y C0 f false 1 m sig hpower hQuotient
    eta0 ((eta0).comp (MM).subtype) (StandardSpecialSchemeCoordinatesR8.Linear.embedding_fixed F L n p f hq)
    (fun u=>StandardSpecialSchemeCoordinatesR8.Linear.embedding_fixed F L n p f hq u.val) lowerAct lowerNorm
local notation "actV" => action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) x b q m hpower hQuotient

theorem action_on_lift (g0 : SpecialLinearGroup (Fin n) F) (m0 : MM)
    (T : Over (Spec (CommRingCat.of L))) (y : T ⟶ X)
    (g : T ⟶ (∏ᶜ VaryingSkewSpecialLinearLangR8.ambientFactors L (Fin n) m).X)
    (hy : y ≫ proj=g ≫ (Qv).quotientMap) :
    (y ≫ (actV (g0,m0)).hom) ≫ proj =
      ((AlgebraicSchemeActionR8.baseMap L T ≫ tuple (eta0 g0))*g*
        (AlgebraicSchemeActionR8.baseMap L T ≫ tuple (eta0 m0.val))⁻¹) ≫ (Qv).quotientMap :=
  VaryingSkewSpecialLinearLangR8.action_on_lift L (Fin n) p WF q b 1 Y C0 f false 1 m sig hpower hQuotient
    eta0 ((eta0).comp (MM).subtype) (StandardSpecialSchemeCoordinatesR8.Linear.embedding_fixed F L n p f hq)
    (fun u=>StandardSpecialSchemeCoordinatesR8.Linear.embedding_fixed F L n p f hq u.val) lowerAct lowerNorm g0 m0 T y g hy

end Feit.SourceMixedVaryingLangR8.Linear

namespace Feit.SourceMixedVaryingLangR8.Unitary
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

local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance
local notation "WF" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "eta0" => StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq
local notation "UH" => SourceMixedQuotientSchemeR8.Unitary.strictAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)
local notation "FS" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1

include hq in
private theorem special_mem_cover (m : MM) : sp m.val∈BB :=
  (SourceUnitaryMixedRegularIntersectionR8.B_special_preimage F L p d n lam hn hLang K hquad e f hq z hgraph false k c1 hc1 true 0 c2 hc2 chi).symm.le m.property

def lowerRestriction (m : MM) : Aut (SpecialLinearSkewStrictFamilyR8.group L (Fin n) WF false 1 0) :=
  UH (SourceMixedFiberSchemeR8.Unitary.specialIntoH F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi m.val (special_mem_cover (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) m))
local notation "lowerAct" => lowerRestriction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)

/-- The original lower subgroup normalizes U0 as actual scheme morphisms. -/
theorem lower_normalizes (q : ℕ) (b : Bool) (Y : GeneralLinearGroup (Fin n) L) (m : MM) :
    HomogeneousQuotientTranslationsR8.Normalizes L
      (i:=SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF q b 1 Y C0 0)
      (eta0 m.val) (lowerAct m).hom := by
  let h := SourceMixedFiberSchemeR8.Unitary.specialIntoH F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi m.val (special_mem_cover (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) m)
  have hs : ∀u : H,
      SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF q b 1 Y C0 0 ≫ (KH u).hom =
        (UH u).hom ≫ SpecialLinearSkewStrictFamilyR8.inclusion L (Fin n) p WF q b 1 Y C0 0 := by
    intro u
    exact SourceUnitaryB00StrictSchemeR8.strictAction_square F L p d n lam hn hLang K hquad e f hq z hgraph c2 hc2 (inc u)
  exact HomogeneousLangFiberProductActionR8.normalizes_of_inner L eta0 KH
    (fun u=>UH u) hs m.val h (SourceMixedFiberSchemeR8.Unitary.special_translation F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi m.val (special_mem_cover (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) m))

variable (x : SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) p chi (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f) (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f)) (b : Bool) (q m : ℕ)
local notation "Y" => unitEmbedding e.toRingHom x.val.left.val
def powerSymmetry : Aut (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)) := KH (@CyclicQuotientActionExtension.powerElement BB inferInstance H
      (SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi) x)
local notation "sig" => powerSymmetry (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x
variable (hpower : (End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p q b 1
  (unitEmbedding e.toRingHom x.val.left.val)))^(m+1)=
  SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1 ≫
    (powerSymmetry (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x).hom)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
def locus : Over (Spec (CommRingCat.of L)) :=
  VaryingSkewSpecialLinearLangR8.locus L (Fin n) p WF q b 1 Y C0 f true 1 m sig hpower hQuotient
local notation "X" => locus (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x b q m hpower hQuotient
local notation "Qv" => VaryingSkewSpecialLinearLangR8.sourceQuotient L (Fin n) p WF q b 1 Y C0 m hQuotient
local notation "proj" => VaryingSkewSpecialLinearLangR8.toQuotient L (Fin n) p WF q b 1 Y C0 f true 1 m sig hpower hQuotient
local notation "tuple" => VaryingSkewSpecialLinearLangR8.tuple L (Fin n) p q b 1 Y m
local notation "lowerNorm" => lower_normalizes (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) q b Y

/-- Action of the original special group times the SAME rational lower group. -/
def action : (standardSU F K hquad n × MM) →* Aut X :=
  VaryingSkewSpecialLinearLangR8.action L (Fin n) p WF q b 1 Y C0 f true 1 m sig hpower hQuotient
    eta0 ((eta0).comp (MM).subtype) (StandardSpecialSchemeCoordinatesR8.Unitary.embedding_fixed F K L hquad e n p f hq)
    (fun u=>StandardSpecialSchemeCoordinatesR8.Unitary.embedding_fixed F K L hquad e n p f hq u.val) lowerAct lowerNorm
local notation "actV" => action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x b q m hpower hQuotient

theorem action_on_lift (g0 : standardSU F K hquad n) (m0 : MM)
    (T : Over (Spec (CommRingCat.of L))) (y : T ⟶ X)
    (g : T ⟶ (∏ᶜ VaryingSkewSpecialLinearLangR8.ambientFactors L (Fin n) m).X)
    (hy : y ≫ proj=g ≫ (Qv).quotientMap) :
    (y ≫ (actV (g0,m0)).hom) ≫ proj =
      ((AlgebraicSchemeActionR8.baseMap L T ≫ tuple (eta0 g0))*g*
        (AlgebraicSchemeActionR8.baseMap L T ≫ tuple (eta0 m0.val))⁻¹) ≫ (Qv).quotientMap :=
  VaryingSkewSpecialLinearLangR8.action_on_lift L (Fin n) p WF q b 1 Y C0 f true 1 m sig hpower hQuotient
    eta0 ((eta0).comp (MM).subtype) (StandardSpecialSchemeCoordinatesR8.Unitary.embedding_fixed F K L hquad e n p f hq)
    (fun u=>StandardSpecialSchemeCoordinatesR8.Unitary.embedding_fixed F K L hquad e n p f hq u.val) lowerAct lowerNorm g0 m0 T y g hy

end Feit.SourceMixedVaryingLangR8.Unitary
