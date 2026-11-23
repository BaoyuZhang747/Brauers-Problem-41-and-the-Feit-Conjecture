import Feit.SourceOrbitExactNormalizationR36
import Feit.SourceNoGraphCorrectedActionDataR36
import Feit.SourceMixedFiberCoordinatesR8
import Feit.ConstantSkewLangFiberActionR8

/-! The original normalized no-graph word supplies the complete native
constant-fibre action data. The same l, h, C0 and old regular B0 are retained.
Normal and scalar identities are derived on the actual original SL/SU
points; the corrected period is the exact full-word period. -/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceNoGraphFiberDataR36
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 FiniteUnitaryEigenKernelProfilesR3
open FiniteFieldFixedMatricesR3 SpecialLinearInnerGraphSchemeR8
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8 GroupSchemeInnerEndR12
open HomogeneousSkewFiberSchemeIdentitiesR8 CyclicQuotientActionExtension

namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0 < n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (b : Bool) (k : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀ x, weight L (scalarFrobenius F L) d n lam
    (c.val * ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x) =
      weight L (scalarFrobenius F L) d n lam x)
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam
local notation "WF" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang W
local notation "MM" => SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang W
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p
local notation "old" => SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang
local notation "g0" => SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang
local notation "y0" => SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang g0
local notation "dc" => SourceLinearSpecialRegularWordR8.diagonalCorrection F L p d n lam hn hLang b k c hc
local notation "B0" => (LL).map reg ⊔ Subgroup.closure ({old,old} : Set Ext)
local notation "H" => ((LL).map reg).subgroupOf B0
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)
local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) WF
local notation "inc" => SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) WF C0
local notation "q" => StandardLinearRegularWordR8.preferred F p (if b then 1 else 0) k

variable (f : ℕ) (hq : Nat.card F = p ^ f)
local notation "hW" => SourceLinearCentralizerLangR7.orbit_fibers F L d n lam
local notation "LH" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) WF
local notation "FH" => SourceLeviFrobeniusSchemeR8.Linear.lowerF F L d n lam hn hLang p f hq W hW
local notation "FF" => End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1)
local notation "sigma" => End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p k b 1)
local notation "sp" => StandardLinearRegularExtensionR8.special F n p
local notation "N" => (sp).range
local notation "Z" => VirtualDiagonalCentralizer.centralizer N
local instance specialNormal : (N).Normal :=
  EmbeddedNormalFiberCoordinatesR8.range_normal sp (StandardLinearRegularExtensionR8.action F n p) (StandardLinearRegularExtensionR8.special_conjugation F n p)
local notation "ee" => EmbeddedNormalFiberCoordinatesR8.rangeEquiv sp (StandardLinearRegularExtensionR8.special_injective F n p)
local notation "eta0" => StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq
local notation "eta" => SourceMixedFiberCoordinatesR8.Linear.embedding (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq)
variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3 ≤ n)

include hKL hPerfect hSimple hn3 in
theorem exists_same_word_fiber_data (r : ℕ) (hkr : k * (r + 1) = f)
    (hparity : Even ((if b then 1 else 0 : ℕ) * (r + 1))) (horder : orderOf q = r + 1)
    (Kmodel : Type) [Field Kmodel] [Fintype Kmodel] [Algebra Kmodel L]
    (hGeneralLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomainH : FiniteModelSteinbergR11.Domain Kmodel L LH FH)
    (hDomainG : FiniteModelSteinbergR11.Domain Kmodel L G sigma) :
    ∃ (l : MM) (h : base L ⟶ (G).X),
      let g := SpecialLinearGroup.toGL (l.val * y0)
      let psi := StandardRegularPrimeSchemeR8.Linear.morphism F L n p g b k
      ∃ hN : (H).Normal, letI := hN
        ∃ (hNH : (N).subgroupOf B0 ≤ H) (hC : Z ≤ B0) (hCH : (Z).subgroupOf B0 ≤ H),
          ∃ x : (B0 : Subgroup Ext), x.val = StandardLinearRegularWordR8.word F n p g (if b then 1 else 0) k ∧
            orderOf (QuotientGroup.mk' H x) = r + 1 ∧
            Subgroup.zpowers (QuotientGroup.mk' H x) = ⊤ ∧
            powerElement H x = 1 ∧
            ∃ (A : H →* Aut G) (V : H →* Aut U),
              (∀ v : H, inc ≫ (A v).hom = (V v).hom ≫ inc) ∧
              (∀ v : H, (A v).hom ≫ psi = psi ≫ (A (conjugationAction H x v)).hom) ∧
              (∀ z : N, eta z ≫ (FF).hom.hom = eta z) ∧
              (End.of psi) ^ (r + 1) = FF ≫ (A (powerElement H x)).hom ∧
              (∀ (v : H) (z : N), eta z ≫ (A v).hom.hom.hom =
                eta (SkewLeviFiberProduct.action N B0 v z)) ∧
              (∀ z : N, eta z ≫ psi.hom.hom = eta (SkewLeviFiberProduct.action N B0 x z)) ∧
              (∀ m : (N ⊓ B0 : Subgroup Ext),
                (A (intersectionIntoH N B0 H hNH m)).hom.hom.hom =
                  SchemeGroupTranslationsR8.translate L G
                    (eta (intersectionToN N B0 m)) (eta (intersectionToN N B0 m))) ∧
              (∀ m : (Z ⊓ B0 : Subgroup Ext), A (intersectionIntoH Z B0 H hCH m) = 1) ∧
              pointEnd L FF h = h ∧
              (GroupSchemeImageNormalizerR8.innerHom L G h).symm.conj sigma = End.of psi := by
  obtain ⟨l,h,hword,hLower,hPower,hNorm,hLangPoint,hFixed,hConj⟩ :=
    SourceOrbitExactNormalizationR36.Linear.exists_same_word_normalization
      F L p d n lam hn hLang f hq b k c hc (r + 1) hkr hparity horder Kmodel hGeneralLang hDomainH hDomainG
  let g := SpecialLinearGroup.toGL (l.val * y0)
  let psi := StandardRegularPrimeSchemeR8.Linear.morphism F L n p g b k
  obtain ⟨hN,x,hx,ho,hg,A,V,hA,hV,hpsi,hpoint,hscalar⟩ :=
    SourceNoGraphCorrectedActionDataR36.Linear.exists_corrected_action_data F L d n lam hn hLang p b k c hc l
  letI := hN
  have hregular : B0 ⊓ (reg).range = (LL).map reg :=
    SourceLinearOrbitRegularIntersectionR8.B0_regular_intersection F L p d n lam hn hLang b k c hc b k c hc
  have hNH : (N).subgroupOf B0 ≤ H := by
    intro v hv
    obtain ⟨z,hz⟩ := hv
    exact hregular.le ⟨v.property, ⟨SpecialLinearGroup.toGL z, hz⟩⟩
  have hcent : Z = StandardLinearRegularExtensionR8.scalars F n p :=
    SourceMixedFiberCoordinatesR8.Linear.centralizer_eq_scalars (F := F) (n := n) (p := p) hKL hn3
  have hC : Z ≤ B0 := by
    rw [hcent]
    exact SourceLinearRegularWordCoverR8.scalars_le_B0 F L d n lam hn hLang W p old old
  have hCH : (Z).subgroupOf B0 ≤ H := by
    intro v hv
    rw [hcent] at hv
    obtain ⟨z,hz⟩ := hv
    exact hregular.le ⟨v.property, ⟨GeneralLinearGroup.scalar (Fin n) z, hz⟩⟩
  have ho' : orderOf (QuotientGroup.mk' H x) = r + 1 := ho.trans horder
  have hpe : powerElement H x = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change x.val ^ orderOf (QuotientGroup.mk' H x) = 1
    rw [ho', hx]
    exact hword
  have htranslation (z : SpecialLinearGroup (Fin n) F) :
      (SpecialLinearInnerGraphSchemeR8.innerHom L (Fin n) (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL z))).hom.hom.hom =
        SchemeGroupTranslationsR8.translate L G (eta0 z) (eta0 z) := by
    rw [StandardSpecialSchemeCoordinatesR8.Linear.embedding_point]
    have he : unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL z) =
        SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap F L) z) :=
      (SpecialLinearConjugateCoordinatesR7.toGL_map (Fin n) F (algebraMap F L) z).symm
    rw [he]
    exact SpecialLinearSchemeInnerTranslationR8.inner_translation L (Fin n) (SpecialLinearGroup.map (algebraMap F L) z)
  have hinner (z : SpecialLinearGroup (Fin n) F) : innerEnd L G (eta0 z) =
      End.of (SpecialLinearInnerGraphSchemeR8.innerHom L (Fin n) (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL z))).hom := by
    apply Grp.hom_ext
    change (GroupSchemeImageNormalizerR8.innerIso L G (eta0 z)).hom.hom.hom = _
    rw [GroupSchemeImageNormalizerR8.inner_translation]
    exact (htranslation z).symm
  have hsigma : innerEnd L G (eta0 (l.val * y0)) * sigma = End.of psi := by
    rw [hinner]
    rfl
  rw [hsigma] at hPower hConj
  refine ⟨l,h,hN,hNH,hC,hCH,x,hx,ho',hg,hpe,A,V,hV,hpsi,?_,?_,?_,?_,?_,?_,hFixed,hConj⟩
  · intro z
    exact SourceMixedFiberCoordinatesR8.Linear.embedding_fixed (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq) z
  · rw [hpe, map_one]
    change (End.of psi) ^ (r + 1) = FF ≫ 𝟙 G
    rw [Category.comp_id]
    exact hPower
  · intro v z
    apply Eq.trans ?_ (SourceMixedFiberCoordinatesR8.Linear.embedding_conjugation (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq) v.val.val z).symm
    change eta0 ((ee).symm z) ≫ (A v).hom.hom.hom = _
    rw [StandardSpecialSchemeCoordinatesR8.Linear.embedding_point,
      StandardSpecialSchemeCoordinatesR8.Linear.embedding_point,
      ← AlgebraicSchemeBasePointsR8.pointEquiv_natural]
    exact congrArg (AlgebraicSchemeBasePointsR8.pointEquiv L G) (hpoint v ((ee).symm z))
  · intro z
    apply Eq.trans ?_ (SourceMixedFiberCoordinatesR8.Linear.embedding_conjugation (F := F) (L := L) (n := n) (p := p) (f := f) (hq := hq) x.val z).symm
    change eta0 ((ee).symm z) ≫ psi.hom.hom = _
    rw [hx]
    exact StandardSpecialSchemeCoordinatesR8.Linear.prime_point F L n p f hq g b k ((ee).symm z)
  · intro m
    let z := (ee).symm ⟨m.val,m.property.1⟩
    have hz : sp z = m.val := MonoidHom.apply_ofInjective_symm (StandardLinearRegularExtensionR8.special_injective F n p) ⟨m.val,m.property.1⟩
    rw [hA]
    change (SpecialLinearInnerGraphSchemeR8.innerHom L (Fin n) (unitEmbedding (algebraMap F L) m.val.left)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate L G (eta0 z) (eta0 z)
    rw [← hz]
    exact htranslation z
  · intro m
    have hm := hcent.le m.property.1
    obtain ⟨z,hz⟩ := hm
    exact hscalar _ z (congrArg (fun v : Ext => v.left) hz).symm
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0 < n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) K]
  (f : ℕ) (hq : Nat.card F = p^f)
  (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀ x, weight L (inverseFrobenius F L) d n lam
    (c.val * ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p k) x) =
      weight L (inverseFrobenius F L) d n lam x)
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam
local notation "WF" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e W
local notation "MM" => SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e W
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p
local notation "old" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn true k c hc hLang K hquad e f
local notation "g0" => SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn true k c hc hLang K hquad e
local notation "y0" => SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e g0
local notation "dc" => SourceUnitarySpecialRegularWordR8.diagonalCorrection F L p d n lam hn hLang K hquad e true k c hc
local notation "B0" => (LL).map reg ⊔ Subgroup.closure ({old,old} : Set Ext)
local notation "H" => ((LL).map reg).subgroupOf B0
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)
local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) WF
local notation "inc" => SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) WF C0
local notation "q" => StandardUnitaryRegularWordR8.preferred F K hquad p f (if true then 1 else 0) k

local notation "hW" => SourceUnitaryCentralizerLangR7.orbit_fibers F L d n lam
local notation "LH" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) WF
local notation "FH" => SourceLeviFrobeniusSchemeR8.Unitary.lowerF F L d n lam hn hLang p f hq W hW
local notation "FF" => End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1)
local notation "sigma" => End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p k true 1)
local notation "sp" => StandardUnitaryRegularExtensionR8.special F K hquad n p
local notation "N" => (sp).range
local notation "Z" => VirtualDiagonalCentralizer.centralizer N
local instance specialNormal : (N).Normal :=
  EmbeddedNormalFiberCoordinatesR8.range_normal sp (StandardUnitaryRegularExtensionR8.action F K hquad n p) (StandardUnitaryRegularExtensionR8.special_conjugation F K hquad n p)
local notation "ee" => EmbeddedNormalFiberCoordinatesR8.rangeEquiv sp (StandardUnitaryRegularExtensionR8.special_injective F K hquad n p)
local notation "eta0" => StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq
local notation "eta" => SourceMixedFiberCoordinatesR8.Unitary.embedding (F := F) (K := K) (L := L) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq)
variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (hn3 : 3 ≤ n)

private theorem original_inner_translation (z : standardSU F K hquad n) :
    (SpecialLinearInnerGraphSchemeR8.innerHom L (Fin n) (unitEmbedding e.toRingHom z.val)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate L G (eta0 z) (eta0 z) := by
  rw [StandardSpecialSchemeCoordinatesR8.Unitary.embedding_point]
  let zK : SpecialLinearGroup (Fin n) K :=
    ⟨z.val.val, ((mem_standardSU F K hquad n z.val).mp z.property).2⟩
  have hzK : SpecialLinearGroup.toGL zK = z.val := by apply Units.ext; rfl
  have he : unitEmbedding e.toRingHom z.val = SpecialLinearGroup.toGL (SpecialLinearGroup.map e.toRingHom zK) := by
    rw [← hzK]
    exact (SpecialLinearConjugateCoordinatesR7.toGL_map (Fin n) K e.toRingHom zK).symm
  rw [he]
  exact SpecialLinearSchemeInnerTranslationR8.inner_translation L (Fin n) (SpecialLinearGroup.map e.toRingHom zK)

private theorem original_inner_end (z : standardSU F K hquad n) : innerEnd L G (eta0 z) =
    End.of (SpecialLinearInnerGraphSchemeR8.innerHom L (Fin n) (unitEmbedding e.toRingHom z.val)).hom := by
  apply Grp.hom_ext
  change (GroupSchemeImageNormalizerR8.innerIso L G (eta0 z)).hom.hom.hom = _
  rw [GroupSchemeImageNormalizerR8.inner_translation]
  exact (original_inner_translation (F := F) (L := L) (K := K) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq) z).symm

include hKL hPerfect hSimple hn3 in
theorem exists_same_word_fiber_data (r : ℕ) (hkr : k * (r + 1) = f)
    (hodd : Odd (r + 1)) (horder : orderOf q = r + 1)
    (Kmodel : Type) [Field Kmodel] [Fintype Kmodel] [Algebra Kmodel L]
    (hGeneralLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomainH : FiniteModelSteinbergR11.Domain Kmodel L LH FH)
    (hDomainG : FiniteModelSteinbergR11.Domain Kmodel L G sigma) :
    ∃ (l : MM) (h : base L ⟶ (G).X),
      let g := toGU F K hquad n (l.val * y0)
      let psi := StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e g true k
      ∃ hN : (H).Normal, letI := hN
        ∃ (hNH : (N).subgroupOf B0 ≤ H) (hC : Z ≤ B0) (hCH : (Z).subgroupOf B0 ≤ H),
          ∃ x : (B0 : Subgroup Ext), x.val = StandardUnitaryRegularWordR8.word F K hquad n p g f 1 k ∧
            orderOf (QuotientGroup.mk' H x) = r + 1 ∧
            Subgroup.zpowers (QuotientGroup.mk' H x) = ⊤ ∧
            powerElement H x = 1 ∧
            ∃ (A : H →* Aut G) (V : H →* Aut U),
              (∀ v : H, inc ≫ (A v).hom = (V v).hom ≫ inc) ∧
              (∀ v : H, (A v).hom ≫ psi = psi ≫ (A (conjugationAction H x v)).hom) ∧
              (∀ z : N, eta z ≫ (FF).hom.hom = eta z) ∧
              (End.of psi) ^ (r + 1) = FF ≫ (A (powerElement H x)).hom ∧
              (∀ (v : H) (z : N), eta z ≫ (A v).hom.hom.hom =
                eta (SkewLeviFiberProduct.action N B0 v z)) ∧
              (∀ z : N, eta z ≫ psi.hom.hom = eta (SkewLeviFiberProduct.action N B0 x z)) ∧
              (∀ m : (N ⊓ B0 : Subgroup Ext),
                (A (intersectionIntoH N B0 H hNH m)).hom.hom.hom =
                  SchemeGroupTranslationsR8.translate L G
                    (eta (intersectionToN N B0 m)) (eta (intersectionToN N B0 m))) ∧
              (∀ m : (Z ⊓ B0 : Subgroup Ext), A (intersectionIntoH Z B0 H hCH m) = 1) ∧
              pointEnd L FF h = h ∧
              (GroupSchemeImageNormalizerR8.innerHom L G h).symm.conj sigma = End.of psi := by
  obtain ⟨l,h,hword,hLower,hPower,hNorm,hLangPoint,hFixed,hConj⟩ :=
    SourceOrbitExactNormalizationR36.Unitary.exists_same_word_normalization
      F L p d n lam hn hLang K hquad e f hq k c hc (r + 1) hkr hodd horder Kmodel hGeneralLang hDomainH hDomainG
  let g := toGU F K hquad n (l.val * y0)
  let psi := StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e g true k
  obtain ⟨hN,x,hx,ho,hg,A,V,hA,hV,hpsi,hpoint,hscalar⟩ :=
    SourceNoGraphCorrectedActionDataR36.Unitary.exists_corrected_action_data F L d n lam hn hLang K hquad e p f hq true k c hc l
  letI := hN
  have hregular : B0 ⊓ (reg).range = (LL).map reg :=
    SourceUnitaryOrbitRegularIntersectionR8.B0_regular_intersection F L p d n lam hn hLang K hquad e f hq true k c hc true k c hc
  have hNH : (N).subgroupOf B0 ≤ H := by
    intro v hv
    obtain ⟨z,hz⟩ := hv
    exact hregular.le ⟨v.property, ⟨toGU F K hquad n z, hz⟩⟩
  have hcent : Z = StandardUnitaryRegularExtensionR8.scalars F K hquad n p :=
    SourceMixedFiberCoordinatesR8.Unitary.centralizer_eq_scalars (F := F) (K := K) (hquad := hquad) (n := n) (p := p) hKL hn3
  have hC : Z ≤ B0 := by
    rw [hcent]
    exact SourceUnitaryRegularWordCoverR8.scalars_le_B0 F L d n lam hn hLang K hquad e W p old old
  have hCH : (Z).subgroupOf B0 ≤ H := by
    intro v hv
    rw [hcent] at hv
    obtain ⟨z,hz⟩ := hv
    exact hregular.le ⟨v.property, ⟨RegularScalarKernelR8.Unitary.scalar F K hquad n z, hz⟩⟩
  have ho' : orderOf (QuotientGroup.mk' H x) = r + 1 := ho.trans horder
  have hpe : powerElement H x = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change x.val ^ orderOf (QuotientGroup.mk' H x) = 1
    rw [ho', hx]
    exact hword
  have htranslation := original_inner_translation (F := F) (L := L) (K := K) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq)
  have hinner := original_inner_end (F := F) (L := L) (K := K) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq)
  have hsigma : innerEnd L G (eta0 (l.val * y0)) * sigma = End.of psi := by
    rw [hinner]
    rfl
  rw [hsigma] at hPower hConj
  refine ⟨l,h,hN,hNH,hC,hCH,x,hx,ho',hg,hpe,A,V,hV,hpsi,?_,?_,?_,?_,?_,?_,hFixed,hConj⟩
  · intro z
    exact SourceMixedFiberCoordinatesR8.Unitary.embedding_fixed (F := F) (K := K) (L := L) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq) z
  · rw [hpe, map_one]
    change (End.of psi) ^ (r + 1) = FF ≫ 𝟙 G
    rw [Category.comp_id]
    exact hPower
  · intro v z
    apply Eq.trans ?_ (SourceMixedFiberCoordinatesR8.Unitary.embedding_conjugation (F := F) (K := K) (L := L) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq) v.val.val z).symm
    change eta0 ((ee).symm z) ≫ (A v).hom.hom.hom = _
    exact
      (congrArg (fun t : AlgebraicSchemeActionR8.base L ⟶ (G).X =>
          t ≫ (A v).hom.hom.hom)
        (StandardSpecialSchemeCoordinatesR8.Unitary.embedding_point
          F K L hquad e n p f hq ((ee).symm z))).trans
      ((AlgebraicSchemeBasePointsR8.pointEquiv_natural L (A v).hom
        (StandardRegularPrimeSchemeR8.Unitary.originalPoint
          F K L hquad n e ((ee).symm z))).symm.trans
      ((congrArg (AlgebraicSchemeBasePointsR8.pointEquiv L G)
          (hpoint v ((ee).symm z))).trans
        (StandardSpecialSchemeCoordinatesR8.Unitary.embedding_point
          F K L hquad e n p f hq _).symm))
  · intro z
    apply Eq.trans ?_ (SourceMixedFiberCoordinatesR8.Unitary.embedding_conjugation (F := F) (K := K) (L := L) (hquad := hquad) (e := e) (n := n) (p := p) (f := f) (hq := hq) x.val z).symm
    change eta0 ((ee).symm z) ≫ psi.hom.hom = _
    rw [hx]
    exact StandardSpecialSchemeCoordinatesR8.Unitary.prime_point F K L hquad e n p f hq g true k ((ee).symm z)
  · intro m
    let z := (ee).symm ⟨m.val,m.property.1⟩
    have hz : sp z = m.val := MonoidHom.apply_ofInjective_symm (StandardUnitaryRegularExtensionR8.special_injective F K hquad n p) ⟨m.val,m.property.1⟩
    rw [hA]
    change (SpecialLinearInnerGraphSchemeR8.innerHom L (Fin n) (unitEmbedding e.toRingHom m.val.left.val)).hom.hom.hom =
      SchemeGroupTranslationsR8.translate L G (eta0 z) (eta0 z)
    rw [← hz]
    exact htranslation z
  · intro m
    have hm := hcent.le m.property.1
    obtain ⟨z,hz⟩ := hm
    exact hscalar _ z.val (congrArg (fun v : Ext => v.left.val) hz).symm
end Unitary

end Feit.SourceNoGraphFiberDataR36
