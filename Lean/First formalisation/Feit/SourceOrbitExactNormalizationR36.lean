import Feit.SourceOrbitLeviPrimeR36
import Feit.TypeARegularNormSeedR36
import Feit.TypeARegularWordNormR36
import Feit.GroupSchemeLeviExactNormNormalizationR36
import Feit.SourceLeviSchemeFixedPointsR8
import Feit.SourceLinearSpecialRegularGroupsR8
import Feit.SourceUnitarySpecialRegularGroupsR8
import Feit.SourceLinearOrbitRegularIntersectionR8
import Feit.SourceUnitaryOrbitRegularIntersectionR8
import Feit.SpecialLinearSchemeInnerTranslationR8

/-! Original no-pure-graph normalization at the SAME selected source word.
The finite regular intersection supplies the seed. The actual source Levi
and its fixed-point equivalence then give the rational correction, exact
full-word period, and rational conjugating point. The selected period and
parity are native generator outputs; no norm solution or lower return is
an external input. C0 and the later Lang witness remain distinct. -/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceOrbitExactNormalizationR36
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeNormTransportR12 LangNormCarrier
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 FiniteUnitaryEigenKernelProfilesR3
open FiniteFieldFixedMatricesR3 SpecialLinearCentralizerSchemeR6
open SpecialLinearConjugateAmbientSchemeR8

private theorem lower_return (L : Type) [Field L]
    (H G : Grp (Over (Spec (CommRingCat.of L))))
    (i : H ⟶ G) [Mono i.hom.hom] (tau FH : End H) (sigma FF : End G)
    (y : base L ⟶ H.X) (y0 : base L ⟶ G.X) (r : ℕ)
    (hroot : sigma ^ r = FF)
    (hnorm : pointMap L i y = twistedProduct (pointEnd L sigma) y0 r)
    (htau : tau ≫ i = i ≫ (innerEnd L G y0 * sigma))
    (hF : FH ≫ i = i ≫ FF) : tau ^ r = innerEnd L H y * FH := by
  have hu : (innerEnd L G y0 * sigma) ^ r = innerEnd L G (pointMap L i y) * FF := by
    rw [GroupSchemeInnerCorrectionR12.corrected_power, hroot, ← hnorm]
  have hp : ∀ m : ℕ, (tau ^ m) ≫ i = i ≫ ((innerEnd L G y0 * sigma) ^ m) := by
    intro m
    induction m with
    | zero => simp only [pow_zero, End.one_def, Category.id_comp, Category.comp_id]
    | succ m ih =>
      calc
        (tau ^ (m + 1)) ≫ i = (tau ^ m) ≫ (tau ≫ i) := by
          simp only [pow_succ', End.mul_def, Category.assoc]
        _ = (tau ^ m) ≫ (i ≫ (innerEnd L G y0 * sigma)) := by rw [htau]
        _ = i ≫ ((innerEnd L G y0 * sigma) ^ (m + 1)) := by
          rw [← Category.assoc, ih]
          simp only [pow_succ', End.mul_def, Category.assoc]
  have hs : (tau ^ r) ≫ i = (innerEnd L H y * FH) ≫ i :=
    ((hp r).trans (congrArg (fun z => i ≫ z) hu)).trans
      (FiniteModelFixedInclusionR12.corrected_intertwines L i FH FF hF y).symm
  apply Grp.hom_ext
  apply (cancel_mono i.hom.hom).mp
  exact congrArg (fun z : H ⟶ G => z.hom.hom) hs

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

namespace Linear
variable (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0 < n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  [Algebra (ZMod p) F] (f : ℕ) (hq : Nat.card F = p ^ f)
  (b : Bool) (k : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀ x, weight L (scalarFrobenius F L) d n lam
    (c.val * ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x) =
      weight L (scalarFrobenius F L) d n lam x)
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam
local notation "hW" => SourceLinearCentralizerLangR7.orbit_fibers F L d n lam
local notation "w" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang W
local notation "MM" => SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang W
local notation "G" => specialGroup L (Fin n) (fun _ => 0)
local notation "H" => specialGroup L (Fin n) w
local notation "inc" => inclusion L (Fin n) w C0
local notation "FH" => SourceLeviFrobeniusSchemeR8.Linear.lowerF F L d n lam hn hLang p f hq W hW
local notation "FF" => End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1)
local notation "sigma" => End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p k b 1)
local notation "tau" => SourceOrbitLeviPrimeR36.Linear.lowerWord F L p d n lam hn hLang b k c hc
local notation "E" => SourceLeviSchemeFixedPointsR8.Linear.originalEquiv F L d n lam hn hLang p f hq W hW
local notation "eta" => StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq
local notation "g0" => SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang
local notation "y0" => SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang g0
local notation "q" => StandardLinearRegularWordR8.preferred F p (if b then 1 else 0) k

private theorem original_inner (g : SpecialLinearGroup (Fin n) F) :
    innerEnd L G (eta g) =
      End.of (SpecialLinearInnerGraphSchemeR8.innerHom L (Fin n)
        (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL g))).hom := by
  apply Grp.hom_ext
  change (GroupSchemeImageNormalizerR8.innerIso L G (eta g)).hom.hom.hom = _
  rw [GroupSchemeImageNormalizerR8.inner_translation,
    StandardSpecialSchemeCoordinatesR8.Linear.embedding_point]
  have he : unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL g) =
      SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap F L) g) :=
    (SpecialLinearConjugateCoordinatesR7.toGL_map (Fin n) F (algebraMap F L) g).symm
  rw [he]
  exact (SpecialLinearSchemeInnerTranslationR8.inner_translation L (Fin n)
    (SpecialLinearGroup.map (algebraMap F L) g)).symm

theorem exists_same_word_normalization (r : ℕ) (hkr : k * r = f)
    (hparity : Even ((if b then 1 else 0 : ℕ) * r)) (horder : orderOf q = r)
    (Kmodel : Type) [Field Kmodel] [Fintype Kmodel] [Algebra Kmodel L]
    (hGeneralLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomainH : FiniteModelSteinbergR11.Domain Kmodel L H FH)
    (hDomainG : FiniteModelSteinbergR11.Domain Kmodel L G sigma) :
    ∃ (l : MM) (h : base L ⟶ (G).X),
      (StandardLinearRegularWordR8.word F n p (SpecialLinearGroup.toGL (l.val * y0))
        (if b then 1 else 0) k) ^ r = 1 ∧
      (innerEnd L H (E l).val * tau) ^ r = FH ∧
      (innerEnd L G (eta (l.val * y0)) * sigma) ^ r = FF ∧
      twistedProduct (pointEnd L sigma) (eta (l.val * y0)) r = 1 ∧
      h⁻¹ * pointEnd L sigma h = eta (l.val * y0) ∧
      pointEnd L FF h = h ∧
      (GroupSchemeImageNormalizerR8.innerHom L G h).symm.conj sigma =
        innerEnd L G (eta (l.val * y0)) * sigma := by
  letI : Mono (inc).hom.hom := SpecialLinearLeviRestrictionR8.inclusion_mono_over L (Fin n) w C0
  have hroot : sigma ^ r = FF := by
    rw [SpecialLinearPrimeWordRelationsR8.word_power, hkr,
      SpecialLinearPrimeWordRelationsR8.word_product]
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, one_pow, one_mul]
    | true =>
      rcases (show Even r by simpa using hparity) with ⟨s, hs⟩
      simp only [↓reduceIte, Bool.false_eq_true] 
      rw [hs, ← two_mul, pow_mul, SpecialLinearPolynomialPeriodR8.graph_square,
        one_pow, one_mul]
  have hbare : End.of (StandardRegularPrimeSchemeR8.Linear.morphism F L n p 1 b k) = sigma := by
    change sigma ≫ (SpecialLinearInnerGraphSchemeR8.innerHom L (Fin n)
      (unitEmbedding (algebraMap F L) 1)).hom = sigma
    rw [map_one, map_one]
    exact Category.comp_id _
  have hemb (x : SpecialLinearGroup (Fin n) F) :
      eta (StandardLinearGraphFieldOuterR7.productAction F (Fin n) p q x) =
        pointEnd L sigma (eta x) := by
    rw [← hbare]
    change eta (StandardLinearGraphFieldOuterR7.productAction F (Fin n) p
      (StandardLinearRegularWordR8.preferred F p (if b then 1 else 0) k) x) =
        eta x ≫ (StandardRegularPrimeSchemeR8.Linear.morphism F L n p 1 b k).hom.hom
    have hh := StandardSpecialSchemeCoordinatesR8.Linear.prime_point F L n p f hq 1 b k x
    simpa only [StandardLinearRegularWordR8.word,
      StandardLinearRegularExtensionR8.action_element, map_one, one_mul] using hh.symm
  have hinter := SourceLinearOrbitRegularIntersectionR8.B0_regular_intersection
    F L p d n lam hn hLang b k c hc b k c hc
  rw [← SourceLinearSpecialRegularGroupsR8.B0_eq F L p d n lam hn hLang W
    b k c hc b k c hc] at hinter
  obtain ⟨ys, _, _, hyn⟩ := TypeARegularNormSeedR36.exists_same_word_seed
    (StandardLinearRegularActionR8.productAction F (Fin n) p)
    (StandardLinearGraphFieldOuterR7.productAction F (Fin n) p)
    SpecialLinearGroup.toGL eta (pointEnd L sigma) q y0 r LL
    (StandardLinearRegularActionR8.square F (Fin n) p q) hemb horder hinter
  let y : MM := ⟨ys.val, by
    rw [SourceLinearRationalWeightSubgroupR6.rationalM_eq_comap]
    exact ys.property⟩
  have hnorm : pointMap L inc (E y).val = twistedProduct (pointEnd L sigma) (eta y0) r :=
    (SourceLeviSchemeFixedPointsR8.Linear.originalEquiv_inclusion
      F L d n lam hn hLang p f hq W hW y).trans hyn
  have htau : tau ≫ inc = inc ≫ (innerEnd L G (eta y0) * sigma) := by
    rw [original_inner (F := F) (L := L) (p := p) (n := n) (f := f) (hq := hq)]
    exact SourceOrbitLeviPrimeR36.Linear.lowerWord_square F L p d n lam hn hLang b k c hc
  have hF : FH ≫ inc = inc ≫ FF :=
    SourceLeviFrobeniusSchemeR8.Linear.lowerF_square F L d n lam hn hLang p f hq W hW
  have hreturn := lower_return L H G inc tau FH sigma FF (E y).val (eta y0) r hroot hnorm htau hF
  obtain ⟨bn, h, _, hfix, hpH, hpG, hone, hh, hf, hconj⟩ :=
    GroupSchemeLeviExactNormNormalizationR36.exists_exact_norm_normalization Kmodel L H G
      hGeneralLang inc tau FH sigma FF hDomainH hDomainG (E y).val
      ⟨eta y0, StandardSpecialSchemeCoordinatesR8.Linear.embedding_fixed F L n p f hq y0⟩
      r hroot hnorm hreturn htau hF
  let l : MM := (E).symm ⟨bn, hfix⟩
  have hel : (E l).val = bn := congrArg Subtype.val ((E).apply_symm_apply ⟨bn, hfix⟩)
  have hl : pointMap L inc bn = eta l.val := by
    rw [← hel]
    exact SourceLeviSchemeFixedPointsR8.Linear.originalEquiv_inclusion F L d n lam hn hLang p f hq W hW l
  have hm : pointMap L inc bn * eta y0 = eta (l.val * y0) := by rw [hl, map_mul]
  rw [hm] at hpG hone hh hconj
  refine ⟨l, h, ?_, ?_, hpG, hone, hh, hf, hconj⟩
  · apply TypeARegularWordNormR36.Linear.word_power_of_exact_norm F L n p f hq (l.val * y0) b k r _ horder
    rw [hbare]
    exact hone
  · rw [hel]
    exact hpH
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0 < n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  [Algebra (ZMod p) K] (f : ℕ) (hq : Nat.card F = p ^ f)
  (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀ x, weight L (inverseFrobenius F L) d n lam
    (c.val * ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p k) x) =
      weight L (inverseFrobenius F L) d n lam x)
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam
local notation "hW" => SourceUnitaryCentralizerLangR7.orbit_fibers F L d n lam
local notation "w" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e W
local notation "MM" => SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e W
local notation "G" => specialGroup L (Fin n) (fun _ => 0)
local notation "H" => specialGroup L (Fin n) w
local notation "inc" => inclusion L (Fin n) w C0
local notation "FH" => SourceLeviFrobeniusSchemeR8.Unitary.lowerF F L d n lam hn hLang p f hq W hW
local notation "FF" => End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1)
local notation "sigma" => End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p k true 1)
local notation "tau" => SourceOrbitLeviPrimeR36.Unitary.lowerWord F L p d n lam hn hLang K hquad e true k c hc
local notation "E" => SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv F L d n lam hn hLang p f hq W hW K hquad e
local notation "eta" => StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq
local notation "g0" => SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn true k c hc hLang K hquad e
local notation "y0" => SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e g0
local notation "q" => StandardUnitaryRegularWordR8.preferred F K hquad p f 1 k

private theorem original_inner (g : standardSU F K hquad n) :
    innerEnd L G (eta g) =
      End.of (SpecialLinearInnerGraphSchemeR8.innerHom L (Fin n)
        (unitEmbedding e.toRingHom g.val)).hom := by
  apply Grp.hom_ext
  change (GroupSchemeImageNormalizerR8.innerIso L G (eta g)).hom.hom.hom = _
  rw [GroupSchemeImageNormalizerR8.inner_translation,
    StandardSpecialSchemeCoordinatesR8.Unitary.embedding_point]
  let gK : SpecialLinearGroup (Fin n) K :=
    ⟨g.val.val, ((mem_standardSU F K hquad n g.val).mp g.property).2⟩
  have hgK : SpecialLinearGroup.toGL gK = g.val := by apply Units.ext; rfl
  have he : unitEmbedding e.toRingHom g.val =
      SpecialLinearGroup.toGL (SpecialLinearGroup.map e.toRingHom gK) := by
    rw [← hgK]
    exact (SpecialLinearConjugateCoordinatesR7.toGL_map (Fin n) K e.toRingHom gK).symm
  rw [he]
  exact (SpecialLinearSchemeInnerTranslationR8.inner_translation L (Fin n)
    (SpecialLinearGroup.map e.toRingHom gK)).symm

theorem exists_same_word_normalization (r : ℕ) (hkr : k * r = f)
    (hodd : Odd r) (horder : orderOf q = r)
    (Kmodel : Type) [Field Kmodel] [Fintype Kmodel] [Algebra Kmodel L]
    (hGeneralLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomainH : FiniteModelSteinbergR11.Domain Kmodel L H FH)
    (hDomainG : FiniteModelSteinbergR11.Domain Kmodel L G sigma) :
    ∃ (l : MM) (h : base L ⟶ (G).X),
      (StandardUnitaryRegularWordR8.word F K hquad n p (toGU F K hquad n (l.val * y0))
        f 1 k) ^ r = 1 ∧
      (innerEnd L H (E l).val * tau) ^ r = FH ∧
      (innerEnd L G (eta (l.val * y0)) * sigma) ^ r = FF ∧
      twistedProduct (pointEnd L sigma) (eta (l.val * y0)) r = 1 ∧
      h⁻¹ * pointEnd L sigma h = eta (l.val * y0) ∧
      pointEnd L FF h = h ∧
      (GroupSchemeImageNormalizerR8.innerHom L G h).symm.conj sigma =
        innerEnd L G (eta (l.val * y0)) * sigma := by
  letI : Mono (inc).hom.hom := SpecialLinearLeviRestrictionR8.inclusion_mono_over L (Fin n) w C0
  have hroot : sigma ^ r = FF := by
    rw [SpecialLinearPrimeWordRelationsR8.word_power, hkr,
      SpecialLinearPrimeWordRelationsR8.word_product]
    simp only [↓reduceIte]
    rcases hodd with ⟨s, hs⟩
    rw [hs, pow_succ, pow_mul, SpecialLinearPolynomialPeriodR8.graph_square,
      one_pow, one_mul]
  have hbare : End.of (StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e 1 true k) = sigma := by
    change sigma ≫ (SpecialLinearInnerGraphSchemeR8.innerHom L (Fin n)
      (unitEmbedding e.toRingHom 1)).hom = sigma
    rw [map_one, map_one]
    exact Category.comp_id _
  have hemb (x : standardSU F K hquad n) :
      eta (StandardUnitaryRegularActionR8.specialAction F K hquad n p q x) =
        pointEnd L sigma (eta x) := by
    rw [← hbare]
    change eta (StandardUnitaryRegularActionR8.specialAction F K hquad n p
      (StandardUnitaryRegularWordR8.preferred F K hquad p f 1 k) x) =
        eta x ≫ (StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e 1 true k).hom.hom
    have hh := StandardSpecialSchemeCoordinatesR8.Unitary.prime_point F K L hquad e n p f hq 1 true k x
    simpa only [StandardUnitaryRegularWordR8.word,
      StandardUnitaryRegularExtensionR8.action_element, map_one, one_mul, ite_true] using hh.symm
  have hinter := SourceUnitaryOrbitRegularIntersectionR8.B0_regular_intersection
    F L p d n lam hn hLang K hquad e f hq true k c hc true k c hc
  rw [← SourceUnitarySpecialRegularGroupsR8.B0_eq F L p d n lam hn hLang K hquad e f W
    true k c hc true k c hc] at hinter
  obtain ⟨ys, _, _, hyn⟩ := TypeARegularNormSeedR36.exists_same_word_seed
    (StandardUnitaryRegularActionR8.regularAction F K hquad n p)
    (StandardUnitaryRegularActionR8.specialAction F K hquad n p)
    (toGU F K hquad n) eta (pointEnd L sigma) q y0 r LL
    (StandardUnitaryRegularActionR8.square F K hquad n p q) hemb horder hinter
  let y : MM := ⟨ys.val, by
    rw [SourceUnitaryRationalSubgroupR6.rationalM_eq_comap]
    exact ys.property⟩
  have hnorm : pointMap L inc (E y).val = twistedProduct (pointEnd L sigma) (eta y0) r :=
    (SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv_inclusion
      F L d n lam hn hLang p f hq W hW K hquad e y).trans hyn
  have htau : tau ≫ inc = inc ≫ (innerEnd L G (eta y0) * sigma) := by
    rw [original_inner (F := F) (K := K) (L := L) (hquad := hquad) (e := e) (p := p) (n := n) (f := f) (hq := hq)]
    exact SourceOrbitLeviPrimeR36.Unitary.lowerWord_square F L p d n lam hn hLang K hquad e true k c hc
  have hF : FH ≫ inc = inc ≫ FF :=
    SourceLeviFrobeniusSchemeR8.Unitary.lowerF_square F L d n lam hn hLang p f hq W hW
  have hreturn := lower_return L H G inc tau FH sigma FF (E y).val (eta y0) r hroot hnorm htau hF
  obtain ⟨bn, h, _, hfix, hpH, hpG, hone, hh, hf, hconj⟩ :=
    GroupSchemeLeviExactNormNormalizationR36.exists_exact_norm_normalization Kmodel L H G
      hGeneralLang inc tau FH sigma FF hDomainH hDomainG (E y).val
      ⟨eta y0, StandardSpecialSchemeCoordinatesR8.Unitary.embedding_fixed F K L hquad e n p f hq y0⟩
      r hroot hnorm hreturn htau hF
  let l : MM := (E).symm ⟨bn, hfix⟩
  have hel : (E l).val = bn := congrArg Subtype.val ((E).apply_symm_apply ⟨bn, hfix⟩)
  have hl : pointMap L inc bn = eta l.val := by
    rw [← hel]
    exact SourceLeviSchemeFixedPointsR8.Unitary.originalEquiv_inclusion F L d n lam hn hLang p f hq W hW K hquad e l
  have hm : pointMap L inc bn * eta y0 = eta (l.val * y0) := by rw [hl, map_mul]
  rw [hm] at hpG hone hh hconj
  refine ⟨l, h, ?_, ?_, hpG, hone, hh, hf, hconj⟩
  · apply TypeARegularWordNormR36.Unitary.word_power_of_exact_norm F K L hquad e n p f hq (l.val * y0) true k r _ horder
    rw [hbare]
    exact hone
  · rw [hel]
    exact hpH
end Unitary

end Feit.SourceOrbitExactNormalizationR36
