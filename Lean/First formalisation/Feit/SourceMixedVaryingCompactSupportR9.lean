import Feit.SourceMixedVaryingReductionR8
import Feit.VaryingSkewLangCompactSupportR9
import Feit.FiniteBimoduleContractionR8

/-! Fixed compact-support Euler trace under the actual original SL/SU
and SAME rationalM action. The supplied original mixed generator x,
source Lang solution, varying Ui, and head F(U0) are retained literally.
This is transport through the varying-to-original reduction only. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Feit.SourceMixedVaryingCompactSupportR9.Linear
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


local notation "lowerAct" => SourceMixedVaryingLangR8.Linear.lowerRestriction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
variable (x : SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph) p chi (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang) (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang)) (b : Bool) (q m : ℕ)
local notation "Y" => unitEmbedding (algebraMap F L) x.val.left
local notation "sig" => SourceMixedVaryingLangR8.Linear.powerSymmetry (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) x
variable (hpower : (End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p q b 1
  (unitEmbedding (algebraMap F L) x.val.left)))^(m+1)=
  SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1 ≫
    (SourceMixedVaryingLangR8.Linear.powerSymmetry (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) x).hom)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
local notation "lowerNorm" => SourceMixedVaryingLangR8.Linear.lower_normalizes (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) q b Y
local notation "Xv" => SourceMixedVaryingLangR8.Linear.locus (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) x b q m hpower hQuotient
local notation "av" => SourceMixedVaryingLangR8.Linear.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) x b q m hpower hQuotient

local notation "a0" => SourceMixedVaryingReductionR8.Linear.originalAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) x b q m hQuotient
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
variable (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement L)

include hpower in
/-- The actual varying source Lang carrier with its finite-type geometry. -/
def varyingGeometry : ClassicalCompactSupportInterfaceR8.Geometry L :=
  VaryingSkewSpecialLinearLangR8.geometry L (Fin n) p WF q b 1 Y C0 f false 1 m sig hpower hQuotient ⟨0,hn⟩ hOrbit

/-- The exact original one-factor Lang carrier with the SAME full intersection. -/
def originalGeometry : ClassicalCompactSupportInterfaceR8.Geometry L :=
  VaryingSkewLangCompactSupportR9.originalGeometry L (Fin n) p WF q b 1 Y C0 f false 1 m hQuotient ⟨0,hn⟩ hOrbit

local notation "gv" => VaryingSkewSpecialLinearLangR8.geometry L (Fin n) p WF q b 1 Y C0 f false 1 m sig hpower hQuotient ⟨0,hn⟩ hOrbit
local notation "g0" => VaryingSkewLangCompactSupportR9.originalGeometry L (Fin n) p WF q b 1 Y C0 f false 1 m hQuotient ⟨0,hn⟩ hOrbit
variable (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport L p)
variable (hSupport : ClassicalCompactSupportInterfaceR8.SupportInput C)
variable (hIso : ClassicalCompactSupportInterfaceR8.IsomorphismTransportInput C)
variable (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime p)

include hpower hProduct hSupport hIso in
/-- The literal original N times M Euler trace is preserved by reduction. -/
theorem eulerTrace_reduction (g : SpecialLinearGroup (Fin n) F × MM) :
    ClassicalCompactSupportInterfaceR8.eulerTrace C gv ell av g =
      ClassicalCompactSupportInterfaceR8.eulerTrace C g0 ell a0 g :=
  VaryingSkewLangCompactSupportR9.eulerTrace_reduction L (Fin n) p WF q b 1 Y C0 f false 1 m sig hpower hQuotient ⟨0,hn⟩ hOrbit hProduct
    eta0 ((eta0).comp (MM).subtype) (StandardSpecialSchemeCoordinatesR8.Linear.embedding_fixed F L n p f hq)
    (fun u=>StandardSpecialSchemeCoordinatesR8.Linear.embedding_fixed F L n p f hq u.val) lowerAct lowerNorm C hSupport hIso ell g

include hpower hProduct hSupport hIso in
/-- Reduction preserves the literal contraction against the SAME lower function. -/
theorem contract_reduction (beta : MM → ℂ) :
    FiniteBimoduleContractionR8.contract
      (ClassicalCompactSupportInterfaceR8.eulerTrace C gv ell av) beta =
    FiniteBimoduleContractionR8.contract
      (ClassicalCompactSupportInterfaceR8.eulerTrace C g0 ell a0) beta := by
  apply congrArg (fun tau : (SpecialLinearGroup (Fin n) F × MM → ℂ) => FiniteBimoduleContractionR8.contract tau beta)
  funext g
  exact eulerTrace_reduction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq)
    x b q m hpower hQuotient hOrbit hProduct C hSupport hIso ell g

end Feit.SourceMixedVaryingCompactSupportR9.Linear

namespace Feit.SourceMixedVaryingCompactSupportR9.Unitary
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


local notation "lowerAct" => SourceMixedVaryingLangR8.Unitary.lowerRestriction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)
variable (x : SourceUnitaryRegularCharacterCoverR8.B F L d n lam hn hLang K hquad e (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) p chi (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang K hquad e f) (SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang K hquad e f)) (b : Bool) (q m : ℕ)
local notation "Y" => unitEmbedding e.toRingHom x.val.left.val
local notation "sig" => SourceMixedVaryingLangR8.Unitary.powerSymmetry (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x
variable (hpower : (End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L (Fin n) p q b 1
  (unitEmbedding e.toRingHom x.val.left.val)))^(m+1)=
  SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1 ≫
    (SourceMixedVaryingLangR8.Unitary.powerSymmetry (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x).hom)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
local notation "lowerNorm" => SourceMixedVaryingLangR8.Unitary.lower_normalizes (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) q b Y
local notation "Xv" => SourceMixedVaryingLangR8.Unitary.locus (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x b q m hpower hQuotient
local notation "av" => SourceMixedVaryingLangR8.Unitary.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x b q m hpower hQuotient

local notation "a0" => SourceMixedVaryingReductionR8.Unitary.originalAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq) x b q m hQuotient
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
variable (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement L)

include hpower in
/-- The actual varying source Lang carrier with its finite-type geometry. -/
def varyingGeometry : ClassicalCompactSupportInterfaceR8.Geometry L :=
  VaryingSkewSpecialLinearLangR8.geometry L (Fin n) p WF q b 1 Y C0 f true 1 m sig hpower hQuotient ⟨0,hn⟩ hOrbit

/-- The exact original one-factor Lang carrier with the SAME full intersection. -/
def originalGeometry : ClassicalCompactSupportInterfaceR8.Geometry L :=
  VaryingSkewLangCompactSupportR9.originalGeometry L (Fin n) p WF q b 1 Y C0 f true 1 m hQuotient ⟨0,hn⟩ hOrbit

local notation "gv" => VaryingSkewSpecialLinearLangR8.geometry L (Fin n) p WF q b 1 Y C0 f true 1 m sig hpower hQuotient ⟨0,hn⟩ hOrbit
local notation "g0" => VaryingSkewLangCompactSupportR9.originalGeometry L (Fin n) p WF q b 1 Y C0 f true 1 m hQuotient ⟨0,hn⟩ hOrbit
variable (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport L p)
variable (hSupport : ClassicalCompactSupportInterfaceR8.SupportInput C)
variable (hIso : ClassicalCompactSupportInterfaceR8.IsomorphismTransportInput C)
variable (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime p)

include hpower hProduct hSupport hIso in
/-- The literal original N times M Euler trace is preserved by reduction. -/
theorem eulerTrace_reduction (g : standardSU F K hquad n × MM) :
    ClassicalCompactSupportInterfaceR8.eulerTrace C gv ell av g =
      ClassicalCompactSupportInterfaceR8.eulerTrace C g0 ell a0 g :=
  VaryingSkewLangCompactSupportR9.eulerTrace_reduction L (Fin n) p WF q b 1 Y C0 f true 1 m sig hpower hQuotient ⟨0,hn⟩ hOrbit hProduct
    eta0 ((eta0).comp (MM).subtype) (StandardSpecialSchemeCoordinatesR8.Unitary.embedding_fixed F K L hquad e n p f hq)
    (fun u=>StandardSpecialSchemeCoordinatesR8.Unitary.embedding_fixed F K L hquad e n p f hq u.val) lowerAct lowerNorm C hSupport hIso ell g

include hpower hProduct hSupport hIso in
/-- Reduction preserves the literal contraction against the SAME lower function. -/
theorem contract_reduction (beta : MM → ℂ) :
    FiniteBimoduleContractionR8.contract
      (ClassicalCompactSupportInterfaceR8.eulerTrace C gv ell av) beta =
    FiniteBimoduleContractionR8.contract
      (ClassicalCompactSupportInterfaceR8.eulerTrace C g0 ell a0) beta := by
  apply congrArg (fun tau : (standardSU F K hquad n × MM → ℂ) => FiniteBimoduleContractionR8.contract tau beta)
  funext g
  exact eulerTrace_reduction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)
    x b q m hpower hQuotient hOrbit hProduct C hSupport hIso ell g

end Feit.SourceMixedVaryingCompactSupportR9.Unitary

