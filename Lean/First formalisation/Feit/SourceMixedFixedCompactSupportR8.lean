import Feit.SourceMixedFiberCoordinatesR8
import Feit.ConstantSkewLangFiberActionR8
import Feit.SkewLeviCompactSupportR8

/-! The per-generator original fibre/compact-support construction.
The same supplied actual generator, word, quotient order and scheme power
are retained throughout; no second existential generator is selected.
All original normal/scalar/point actions are derived, and quotient data
remain arbitrary actual scheme quotients. Contraction is separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Feit.SourceMixedFixedCompactSupportR8.Linear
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

def lowerEquiv : MM ≃* (NN ⊓ BB : Subgroup Ext) :=
  (MulEquiv.subgroupCongr (SourceLinearMixedRegularIntersectionR8.B_special_preimage F L p d n lam hn hLang z hgraph false k c1 hc1 true 0 c2 hc2 chi).symm).trans
    (EmbeddedNormalFiberCoordinatesR8.intersectionEquiv sp (StandardLinearRegularExtensionR8.special_injective F n p) BB)

local notation "lower" => lowerEquiv (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)

theorem lowerEquiv_toN (m : MM) :
    HomogeneousLangFiberProductActionR8.normalToN NN BB (lower m)=ee m.val := by
  apply Subtype.ext
  rfl

theorem original_tuple (q : ℕ) (psi : End G) (g : SpecialLinearGroup (Fin n) F) :
    HomogeneousSkewOriginalPointCovarianceR8.tuple L q G psi eta (ee g)=
      HomogeneousSkewOriginalPointCovarianceR8.tuple L q G psi eta0 g := by
  change HomogeneousSkewLangTranslationR8.pointTuple L q G psi (eta (ee g))=_
  rw [SourceMixedFiberCoordinatesR8.Linear.embedding_special]
  rfl

include hq hKL hPerfect hSimple hn3 in
theorem quotient_virtual_for_generator (x : BB) (b : Bool) (m : ℕ)
    (hw : x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r))
    (ho : orderOf (QuotientGroup.mk' H x)=m+1)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H x)=⊤)
    (hpower : (End.of (psiOf x.val.left b (f/r)))^(m+1)=
      Fscheme ≫ (KH (CyclicQuotientActionExtension.powerElement H x)).hom) :
      let Y := unitEmbedding (algebraMap F L) x.val.left
      ∀(hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
        (Qc : AlgebraicHomogeneousQuotientStatementR8.QuotientData L (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) m) (∏ᶜ ConstantSkewSpecialLinearLangR8.radicalFactors L (Fin n) WF b 1 m) (ConstantSkewSpecialLinearLangR8.constantInclusion L (Fin n) p WF (f/r) b 1 Y C0 m)) (Tc : AlgebraicHomogeneousQuotientStatementR8.QuotientData L (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) m) (∏ᶜ ConstantSkewSpecialLinearLangR8.imageFactors L (Fin n) WF b 1 m) (ConstantSkewSpecialLinearLangR8.imageInclusion L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x)))),
      ∃aFiber : OddDualityFiberGeometryR2.Ambient NN BB →* Aut (ConstantSkewSpecialLinearLangR8.locus L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc),
        (∀c : VirtualDiagonalCentralizer.centralizer NN,
          aFiber (VirtualDiagonalCentralizer.diagonalInclusion NN BB hC c)=1) ∧
        (∀(g0 : SpecialLinearGroup (Fin n) F) (m0 : MM) (Z : Over (Spec (CommRingCat.of L)))
          (y : Z ⟶ ConstantSkewSpecialLinearLangR8.locus L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc) (g : Z ⟶ (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) m).X),
          y ≫ (HomogeneousLangFiberR8.toQuotient L Qc Tc (ConstantSkewSpecialLinearLangR8.skewWord L (Fin n) p (f/r) b 1 Y m (KH (CyclicQuotientActionExtension.powerElement H x))) (ConstantSkewSpecialLinearLangR8.radicalStep L (Fin n) p WF (f/r) b 1 m) (ConstantSkewSpecialLinearLangR8.radical_square L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x))) (ConstantSkewSpecialLinearLangR8.canonicalOrbit L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc))=g ≫ Qc.quotientMap →
          (y ≫ (aFiber (OddDualityFiberGeometryR2.normalInclusion NN BB (ee g0,lower m0))).hom) ≫ (HomogeneousLangFiberR8.toQuotient L Qc Tc (ConstantSkewSpecialLinearLangR8.skewWord L (Fin n) p (f/r) b 1 Y m (KH (CyclicQuotientActionExtension.powerElement H x))) (ConstantSkewSpecialLinearLangR8.radicalStep L (Fin n) p WF (f/r) b 1 m) (ConstantSkewSpecialLinearLangR8.radical_square L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x))) (ConstantSkewSpecialLinearLangR8.canonicalOrbit L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc))=
            ((AlgebraicSchemeActionR8.baseMap L Z ≫ (HomogeneousSkewOriginalPointCovarianceR8.tuple L m G (End.of (psiOf x.val.left b (f/r))) eta0) g0)*g*
              (AlgebraicSchemeActionR8.baseMap L Z ≫ (HomogeneousSkewOriginalPointCovarianceR8.tuple L m G (End.of (psiOf x.val.left b (f/r))) eta0)
                m0.val)⁻¹) ≫ Qc.quotientMap)
        ∧ ∀ (hAmbient : IsReduced (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) m).X.left)
          (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
          (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport L p)
          (hInt : ClassicalCompactSupportInterfaceR8.IntegerTraceInput C)
          (hInd : ClassicalCompactSupportInterfaceR8.CoefficientIndependenceInput C),
          ∃ V : ClassicalCompactSupportInterfaceR8.CoefficientPrime p →
              VirtualCharacter (VirtualDiagonalCentralizer.Quotient NN BB hC),
            (∀ ell g, VirtualCharacter.character (V ell)
                (VirtualDiagonalCentralizer.quotientMap NN BB hC g)=
              ClassicalCompactSupportInterfaceR8.eulerTrace C (ConstantSkewSpecialLinearLangR8.geometry L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc hAmbient hOrbit) ell aFiber g) ∧
            (∀ ell q, ∃ z : ℤ, VirtualCharacter.character (V ell) q=(z:ℂ)) ∧
            (∀ ell ell', V ell=V ell') := by
  dsimp only
  intro hQuotient Qc Tc
  let Y := unitEmbedding (algebraMap F L) x.val.left
  have hs : ∀v : H,
      ConstantSkewSpecialLinearLangR8.radicalInclusion L (Fin n) p WF (f/r) b 1 Y C0 0 ≫ (KH v).hom=
      (UH v).hom ≫ ConstantSkewSpecialLinearLangR8.radicalInclusion L (Fin n) p WF (f/r) b 1 Y C0 0 := by
    intro v
    exact SourceMixedQuotientSchemeR8.Linear.strict_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) v
  have hi := SourceMixedQuotientSchemeR8.Linear.intertwines (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) x b hw
  have hf := SourceMixedFiberCoordinatesR8.Linear.embedding_fixed (F:=F) (L:=L) (p:=p) (n:=n) (f:=f) (hq:=hq)
  have hK := SourceMixedFiberCoordinatesR8.Linear.subgroup_point (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq)
  have ha := SourceMixedFiberCoordinatesR8.Linear.generator_point (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) x b (f/r) hw
  have hinner := SourceMixedFiberCoordinatesR8.Linear.normal_inner (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq)
  have hzero := SourceMixedFiberCoordinatesR8.Linear.centralizer_zero (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3)
  let aa := ConstantSkewLangFiberActionR8.action L (Fin n) p WF (f/r) b 1 Y C0 m NN BB H x KH UH hs ho hgen hi
    hQuotient Qc Tc eta Fscheme hf hpower hK ha
  have hd := ConstantSkewLangFiberActionR8.diagonal_identity L (Fin n) p WF (f/r) b 1 Y C0 m NN BB H x KH UH hs ho hgen hi
      hQuotient Qc Tc eta Fscheme hf hpower hK ha hC
      (SourceMixedFiberSchemeR8.Linear.centralizer_intersection_le F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi hKL hn3) hzero
  refine ⟨aa,hd,?_,?_⟩
  · intro g0 m0 Z y g hy
    have hh := ConstantSkewLangFiberActionR8.normal_on_lift L (Fin n) p WF (f/r) b 1 Y C0 m NN BB H x KH UH hs ho hgen hi
      hQuotient Qc Tc eta Fscheme hf hpower hK ha (SourceMixedFiberSchemeR8.Linear.special_intersection_le F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi) hinner (ee g0) (lower m0) Z y g hy
    simpa only [lowerEquiv_toN,original_tuple,StandardRegularPrimeSchemeR8.Linear.morphism,
      ConstantSkewSpecialLinearLangR8.correctedWord,Y] using hh
  · intro hAmbient hOrbit C hInt hInd
    let X := ConstantSkewSpecialLinearLangR8.geometry L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc hAmbient hOrbit
    refine ⟨(fun ell=>SkewLeviCompactSupportR8.quotientVirtual C X ell NN BB hC aa hd),?_,?_,?_⟩
    · intro ell g
      exact SkewLeviCompactSupportR8.quotient_values C X ell NN BB hC aa hd g
    · intro ell
      exact SkewLeviCompactSupportR8.quotient_integer C X ell NN BB hC aa hd (Fact.out : p.Prime) hInt
    · intro ell ell'
      exact SkewLeviCompactSupportR8.quotient_coefficient_independent C X ell NN BB hC aa hd
        (Fact.out : p.Prime) hInd ell'

end Feit.SourceMixedFixedCompactSupportR8.Linear

namespace Feit.SourceMixedFixedCompactSupportR8.Unitary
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

def lowerEquiv : MM ≃* (NN ⊓ BB : Subgroup Ext) :=
  (MulEquiv.subgroupCongr (SourceUnitaryMixedRegularIntersectionR8.B_special_preimage F L p d n lam hn hLang K hquad e f hq z hgraph false k c1 hc1 true 0 c2 hc2 chi).symm).trans
    (EmbeddedNormalFiberCoordinatesR8.intersectionEquiv sp (StandardUnitaryRegularExtensionR8.special_injective F K hquad n p) BB)

local notation "lower" => lowerEquiv (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (K:=K) (hquad:=hquad) (e:=e) (f:=f) (hq:=hq)

theorem lowerEquiv_toN (m : MM) :
    HomogeneousLangFiberProductActionR8.normalToN NN BB (lower m)=ee m.val := by
  apply Subtype.ext
  rfl

theorem original_tuple (q : ℕ) (psi : End G) (g : standardSU F K hquad n) :
    HomogeneousSkewOriginalPointCovarianceR8.tuple L q G psi eta (ee g)=
      HomogeneousSkewOriginalPointCovarianceR8.tuple L q G psi eta0 g := by
  change HomogeneousSkewLangTranslationR8.pointTuple L q G psi (eta (ee g))=_
  rw [SourceMixedFiberCoordinatesR8.Unitary.embedding_special]
  rfl

include hq hKL hPerfect hSimple hn3 in
theorem quotient_virtual_for_generator (x : BB) (b : Bool) (m : ℕ) :
    letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
    ∀ (hw : x.val=StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) (f/r))
    (ho : orderOf (QuotientGroup.mk' H x)=m+1)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H x)=⊤)
    (hpower : (End.of (psiOf x.val.left b (f/r)))^(m+1)=
      Fscheme ≫ (KH (CyclicQuotientActionExtension.powerElement H x)).hom),
      let Y := unitEmbedding e.toRingHom x.val.left.val
      ∀(hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
        (Qc : AlgebraicHomogeneousQuotientStatementR8.QuotientData L (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) m) (∏ᶜ ConstantSkewSpecialLinearLangR8.radicalFactors L (Fin n) WF b 1 m) (ConstantSkewSpecialLinearLangR8.constantInclusion L (Fin n) p WF (f/r) b 1 Y C0 m)) (Tc : AlgebraicHomogeneousQuotientStatementR8.QuotientData L (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) m) (∏ᶜ ConstantSkewSpecialLinearLangR8.imageFactors L (Fin n) WF b 1 m) (ConstantSkewSpecialLinearLangR8.imageInclusion L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x)))),
      ∃aFiber : OddDualityFiberGeometryR2.Ambient NN BB →* Aut (ConstantSkewSpecialLinearLangR8.locus L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc),
        (∀c : VirtualDiagonalCentralizer.centralizer NN,
          aFiber (VirtualDiagonalCentralizer.diagonalInclusion NN BB hC c)=1) ∧
        (∀(g0 : standardSU F K hquad n) (m0 : MM) (Z : Over (Spec (CommRingCat.of L)))
          (y : Z ⟶ ConstantSkewSpecialLinearLangR8.locus L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc) (g : Z ⟶ (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) m).X),
          y ≫ (HomogeneousLangFiberR8.toQuotient L Qc Tc (ConstantSkewSpecialLinearLangR8.skewWord L (Fin n) p (f/r) b 1 Y m (KH (CyclicQuotientActionExtension.powerElement H x))) (ConstantSkewSpecialLinearLangR8.radicalStep L (Fin n) p WF (f/r) b 1 m) (ConstantSkewSpecialLinearLangR8.radical_square L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x))) (ConstantSkewSpecialLinearLangR8.canonicalOrbit L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc))=g ≫ Qc.quotientMap →
          (y ≫ (aFiber (OddDualityFiberGeometryR2.normalInclusion NN BB (ee g0,lower m0))).hom) ≫ (HomogeneousLangFiberR8.toQuotient L Qc Tc (ConstantSkewSpecialLinearLangR8.skewWord L (Fin n) p (f/r) b 1 Y m (KH (CyclicQuotientActionExtension.powerElement H x))) (ConstantSkewSpecialLinearLangR8.radicalStep L (Fin n) p WF (f/r) b 1 m) (ConstantSkewSpecialLinearLangR8.radical_square L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x))) (ConstantSkewSpecialLinearLangR8.canonicalOrbit L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc))=
            ((AlgebraicSchemeActionR8.baseMap L Z ≫ (HomogeneousSkewOriginalPointCovarianceR8.tuple L m G (End.of (psiOf x.val.left b (f/r))) eta0) g0)*g*
              (AlgebraicSchemeActionR8.baseMap L Z ≫ (HomogeneousSkewOriginalPointCovarianceR8.tuple L m G (End.of (psiOf x.val.left b (f/r))) eta0)
                m0.val)⁻¹) ≫ Qc.quotientMap)
        ∧ ∀ (hAmbient : IsReduced (∏ᶜ ConstantSkewSpecialLinearLangR8.ambientFactors L (Fin n) m).X.left)
          (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
          (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport L p)
          (hInt : ClassicalCompactSupportInterfaceR8.IntegerTraceInput C)
          (hInd : ClassicalCompactSupportInterfaceR8.CoefficientIndependenceInput C),
          ∃ V : ClassicalCompactSupportInterfaceR8.CoefficientPrime p →
              VirtualCharacter (VirtualDiagonalCentralizer.Quotient NN BB hC),
            (∀ ell g, VirtualCharacter.character (V ell)
                (VirtualDiagonalCentralizer.quotientMap NN BB hC g)=
              ClassicalCompactSupportInterfaceR8.eulerTrace C (ConstantSkewSpecialLinearLangR8.geometry L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc hAmbient hOrbit) ell aFiber g) ∧
            (∀ ell q, ∃ z : ℤ, VirtualCharacter.character (V ell) q=(z:ℂ)) ∧
            (∀ ell ell', V ell=V ell') := by
  letI := SourceUnitaryMixedRegularFieldQuotientR8.B1_normal F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi
  dsimp only
  intro hw ho hgen hpower
  intro hQuotient Qc Tc
  let Y := unitEmbedding e.toRingHom x.val.left.val
  have hs : ∀v : H,
      ConstantSkewSpecialLinearLangR8.radicalInclusion L (Fin n) p WF (f/r) b 1 Y C0 0 ≫ (KH v).hom=
      (UH v).hom ≫ ConstantSkewSpecialLinearLangR8.radicalInclusion L (Fin n) p WF (f/r) b 1 Y C0 0 := by
    intro v
    exact SourceMixedQuotientSchemeR8.Unitary.strict_square (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) v
  have hi := SourceMixedQuotientSchemeR8.Unitary.intertwines (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) x b hw
  have hf := SourceMixedFiberCoordinatesR8.Unitary.embedding_fixed (F:=F) (L:=L) (p:=p) (n:=n) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e)
  have hK := SourceMixedFiberCoordinatesR8.Unitary.subgroup_point (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e)
  have ha := SourceMixedFiberCoordinatesR8.Unitary.generator_point (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) x b (f/r) hw
  have hinner := SourceMixedFiberCoordinatesR8.Unitary.normal_inner (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e)
  have hzero := SourceMixedFiberCoordinatesR8.Unitary.centralizer_zero (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (f:=f) (hq:=hq) (K:=K) (hquad:=hquad) (e:=e) (hKL:=hKL) (hn3:=hn3)
  let aa := ConstantSkewLangFiberActionR8.action L (Fin n) p WF (f/r) b 1 Y C0 m NN BB H x KH UH hs ho hgen hi
    hQuotient Qc Tc eta Fscheme hf hpower hK ha
  have hd := ConstantSkewLangFiberActionR8.diagonal_identity L (Fin n) p WF (f/r) b 1 Y C0 m NN BB H x KH UH hs ho hgen hi
      hQuotient Qc Tc eta Fscheme hf hpower hK ha hC
      (SourceMixedFiberSchemeR8.Unitary.centralizer_intersection_le F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi hKL hn3) hzero
  refine ⟨aa,hd,?_,?_⟩
  · intro g0 m0 Z y g hy
    have hh := ConstantSkewLangFiberActionR8.normal_on_lift L (Fin n) p WF (f/r) b 1 Y C0 m NN BB H x KH UH hs ho hgen hi
      hQuotient Qc Tc eta Fscheme hf hpower hK ha (SourceMixedFiberSchemeR8.Unitary.special_intersection_le F L p d n lam hn hLang K hquad e f hq z hgraph k c1 hc1 c2 hc2 chi) hinner (ee g0) (lower m0) Z y g hy
    simpa only [lowerEquiv_toN,original_tuple,StandardRegularPrimeSchemeR8.Unitary.morphism,
      ConstantSkewSpecialLinearLangR8.correctedWord,Y] using hh
  · intro hAmbient hOrbit C hInt hInd
    let X := ConstantSkewSpecialLinearLangR8.geometry L (Fin n) p WF (f/r) b 1 Y C0 m (KH (CyclicQuotientActionExtension.powerElement H x)) hQuotient Qc Tc hAmbient hOrbit
    refine ⟨(fun ell=>SkewLeviCompactSupportR8.quotientVirtual C X ell NN BB hC aa hd),?_,?_,?_⟩
    · intro ell g
      exact SkewLeviCompactSupportR8.quotient_values C X ell NN BB hC aa hd g
    · intro ell
      exact SkewLeviCompactSupportR8.quotient_integer C X ell NN BB hC aa hd (Fact.out : p.Prime) hInt
    · intro ell ell'
      exact SkewLeviCompactSupportR8.quotient_coefficient_independent C X ell NN BB hC aa hd
        (Fact.out : p.Prime) hInd ell'

end Feit.SourceMixedFixedCompactSupportR8.Unitary
