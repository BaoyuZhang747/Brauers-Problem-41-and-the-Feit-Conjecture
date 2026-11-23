import Feit.SourceChosenLeviSkewLinearEquivR10
import Feit.SourceChosenLeviSkewLinearNamedR10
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

namespace Feit.SourceChosenLeviSkewLinearEquivLawsR10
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
theorem fixedEquiv_value (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi)) (x : BB) (l : LL) (b : Bool)
    (heq : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r))
    (hw : x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r)) (m : ℕ)
    (hpower : (End.of (psiOf x.val.left b (f/r)))^(m+1)=
      Fscheme ≫ (KH (CyclicQuotientActionExtension.powerElement H x)).hom) (g : MM) :
    ((SourceChosenLeviSkewLinearEquivR10.fixedEquiv
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (z:=z) (hgraph:=hgraph) (hKL:=hKL) (hPerfect:=hPerfect) (hSimple:=hSimple)
      (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (k:=k)
      (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) hk x l b heq hw m hpower) g).val=
      HomogeneousSkewLangTranslationR8.pointTuple L m M (psiM l b) (e0 g).val := by
  letI : Mono j:=SpecialLinearLeviRestrictionR8.inclusion_mono L (Fin n) WF C0
  exact SourceLeviSkewResultProjectionsR10.fixedEquiv_value
    L (SpecialLinearGroup (Fin n) F) MM M G j
    (KM (CyclicQuotientActionExtension.powerElement H x))
    (KH (CyclicQuotientActionExtension.powerElement H x))
    (psiM l b) FM (End.of (psiOf x.val.left b (f/r))) m e0 (MM).subtype
    (StandardSpecialSkewFixedPointsR8.Linear.originalEquiv F L n p f hq m
      (KH (CyclicQuotientActionExtension.powerElement H x))
      (End.of (psiOf x.val.left b (f/r))) hpower)
    (SourceChosenLeviSkewLinearNamedR10.chosen_fixed_group_named
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (z:=z) (hgraph:=hgraph) (hKL:=hKL) (hPerfect:=hPerfect) (hSimple:=hSimple)
      (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (k:=k)
      (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) hk x l b heq hw m hpower) g

include hq hKL hPerfect hSimple hn3 in
theorem fixedEquiv_inverse (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi)) (x : BB) (l : LL) (b : Bool)
    (heq : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r))
    (hw : x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r)) (m : ℕ)
    (hpower : (End.of (psiOf x.val.left b (f/r)))^(m+1)=
      Fscheme ≫ (KH (CyclicQuotientActionExtension.powerElement H x)).hom) (q : GroupSchemeFixedPointActionR8.fixedPoints L
      (HomogeneousQuotientProductNaturalityR8.groupMap L (Fin (m+1))
        (fun _=>M) (fun _=>M) (HomogeneousQuotientSkewWordR8.predecessor m)
        (HomogeneousQuotientSkewWordR8.ambientStep L m M
          (KM (CyclicQuotientActionExtension.powerElement H x)) (psiM l b)))) :
    (e0 ((SourceChosenLeviSkewLinearEquivR10.fixedEquiv
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (z:=z) (hgraph:=hgraph) (hKL:=hKL) (hPerfect:=hPerfect) (hSimple:=hSimple)
      (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (k:=k)
      (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) hk x l b heq hw m hpower).symm q)).val=
      GroupSchemeProductNormalizerR8.pointProjection L (Fin (m+1)) (fun _=>M) 0 q.val := by
  letI : Mono j:=SpecialLinearLeviRestrictionR8.inclusion_mono L (Fin n) WF C0
  exact SourceLeviSkewResultProjectionsR10.fixedEquiv_inverse
    L (SpecialLinearGroup (Fin n) F) MM M G j
    (KM (CyclicQuotientActionExtension.powerElement H x))
    (KH (CyclicQuotientActionExtension.powerElement H x))
    (psiM l b) FM (End.of (psiOf x.val.left b (f/r))) m e0 (MM).subtype
    (StandardSpecialSkewFixedPointsR8.Linear.originalEquiv F L n p f hq m
      (KH (CyclicQuotientActionExtension.powerElement H x))
      (End.of (psiOf x.val.left b (f/r))) hpower)
    (SourceChosenLeviSkewLinearNamedR10.chosen_fixed_group_named
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (z:=z) (hgraph:=hgraph) (hKL:=hKL) (hPerfect:=hPerfect) (hSimple:=hSimple)
      (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (k:=k)
      (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) hk x l b heq hw m hpower) q

include hq hKL hPerfect hSimple hn3 in
theorem fixedEquiv_inclusion (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi)) (x : BB) (l : LL) (b : Bool)
    (heq : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r))
    (hw : x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r)) (m : ℕ)
    (hpower : (End.of (psiOf x.val.left b (f/r)))^(m+1)=
      Fscheme ≫ (KH (CyclicQuotientActionExtension.powerElement H x)).hom) (g : MM) :
    ((SourceChosenLeviSkewLinearEquivR10.fixedEquiv
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (z:=z) (hgraph:=hgraph) (hKL:=hKL) (hPerfect:=hPerfect) (hSimple:=hSimple)
      (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (k:=k)
      (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) hk x l b heq hw m hpower) g).val ≫
      (SkewEndomorphismNaturalityR8.productMap j (m+1)).hom.hom=
        (StandardSpecialSkewFixedPointsR8.Linear.originalEquiv F L n p f hq m
          (KH (CyclicQuotientActionExtension.powerElement H x))
          (End.of (psiOf x.val.left b (f/r))) hpower g.val).val := by
  letI : Mono j:=SpecialLinearLeviRestrictionR8.inclusion_mono L (Fin n) WF C0
  exact SourceLeviSkewResultProjectionsR10.fixedEquiv_inclusion
    L (SpecialLinearGroup (Fin n) F) MM M G j
    (KM (CyclicQuotientActionExtension.powerElement H x))
    (KH (CyclicQuotientActionExtension.powerElement H x))
    (psiM l b) FM (End.of (psiOf x.val.left b (f/r))) m e0 (MM).subtype
    (StandardSpecialSkewFixedPointsR8.Linear.originalEquiv F L n p f hq m
      (KH (CyclicQuotientActionExtension.powerElement H x))
      (End.of (psiOf x.val.left b (f/r))) hpower)
    (SourceChosenLeviSkewLinearNamedR10.chosen_fixed_group_named
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (z:=z) (hgraph:=hgraph) (hKL:=hKL) (hPerfect:=hPerfect) (hSimple:=hSimple)
      (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (k:=k)
      (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) hk x l b heq hw m hpower) g

end Feit.SourceChosenLeviSkewLinearEquivLawsR10
