import Feit.SourceRegularLeviSchemeDataR36
import Feit.TypeARegularCyclicQuotientR36
import Feit.SourceLinearSpecialRegularWordR8
import Feit.SourceUnitarySpecialRegularWordR8
import Feit.SourceLinearOrbitRegularIntersectionR8
import Feit.SourceUnitaryOrbitRegularIntersectionR8
import Feit.StandardLinearRegularPreferredR8
import Feit.UnitaryRegularRightArithmeticR8

/-! The SAME Levi correction preserves the original doubled-word quotient
generator. Its actual polynomial action and radical restriction come from
the literal original regular Levi, with all left/scalar coordinates retained.
No quotient order, action, covariance or corrected period is an input. -/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SourceNoGraphCorrectedActionDataR36
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open ScalarLabelWeightedSupportR6 FiniteUnitaryEigenKernelProfilesR3
open FiniteFieldFixedMatricesR3 SpecialLinearInnerGraphSchemeR8

private theorem corrected_quotient
    {G E Q : Type*} [Group G] [Group E] [Group Q]
    (j : G →* E) (pi : E →* Q) (L : Subgroup G) (a : E) (t : L)
    (hpi : pi.ker = j.range)
    (hnormal : Subgroup.closure ({a,a} : Set E) ≤ Subgroup.normalizer (L.map j : Set E))
    (hregular : Subgroup.closure ({a,a} : Set E) ⊓ j.range ≤ L.map j) :
    let B0 := L.map j ⊔ Subgroup.closure ({a,a} : Set E)
    let H := (L.map j).subgroupOf B0
    ∃ hN : H.Normal, letI := hN
      ∃ x : B0, x.val = j t.val * a ∧
        orderOf (QuotientGroup.mk' H x) = orderOf (pi a) ∧
        Subgroup.zpowers (QuotientGroup.mk' H x) = ⊤ := by
  obtain ⟨hN, e, he, ha, ho, hg, hcard⟩ :=
    TypeARegularCyclicQuotientR36.quotient_data j pi L a hpi hnormal hregular
  let B0 := L.map j ⊔ Subgroup.closure ({a,a} : Set E)
  let H := (L.map j).subgroupOf B0
  letI := hN
  let aB : B0 := ⟨a, Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))⟩
  let tB : B0 := ⟨j t.val, Subgroup.mem_sup_left ⟨t.val,t.property,rfl⟩⟩
  have ht : QuotientGroup.mk' H tB = 1 :=
    (QuotientGroup.eq_one_iff tB).mpr (show tB ∈ H from ⟨t.val,t.property,rfl⟩)
  have hx : QuotientGroup.mk' H (tB * aB) = QuotientGroup.mk' H aB := by
    rw [map_mul, ht, one_mul]
  refine ⟨hN, tB * aB, rfl, ?_, ?_⟩
  · rw [hx]
    exact ho
  · rw [hx]
    exact hg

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

theorem exists_corrected_action_data (l : MM) :
    let g := SpecialLinearGroup.toGL (l.val * y0)
    let word := StandardLinearRegularWordR8.word F n p g (if b then 1 else 0) k
    ∃ hN : (H).Normal, letI := hN
      ∃ x : (B0 : Subgroup Ext), x.val = word ∧
        orderOf (QuotientGroup.mk' H x) = orderOf q ∧
        Subgroup.zpowers (QuotientGroup.mk' H x) = ⊤ ∧
        ∃ (A : H →* Aut G) (V : H →* Aut U),
          (∀ h : H, A h = innerHom L (Fin n) (unitEmbedding (algebraMap F L) h.val.val.left)) ∧
          (∀ h : H, inc ≫ (A h).hom = (V h).hom ≫ inc) ∧
          (∀ h : H, (A h).hom ≫ StandardRegularPrimeSchemeR8.Linear.morphism F L n p g b k =
            StandardRegularPrimeSchemeR8.Linear.morphism F L n p g b k ≫
              (A (conjugationAction H x h)).hom) ∧
          (∀ (h : H) (z : SpecialLinearGroup (Fin n) F),
            StandardRegularPrimeSchemeR8.Linear.originalPoint F L n z ≫ (A h).hom.hom.hom =
              StandardRegularPrimeSchemeR8.Linear.originalPoint F L n
                (StandardLinearRegularExtensionR8.action F n p h.val.val z)) ∧
          (∀ (h : H) (z : Fˣ), h.val.val.left = GeneralLinearGroup.scalar (Fin n) z → A h = 1) := by
  let g := SpecialLinearGroup.toGL (l.val * y0)
  let word := StandardLinearRegularWordR8.word F n p g (if b then 1 else 0) k
  have hl : SpecialLinearGroup.toGL l.val ∈ LL :=
    (SourceLinearRationalWeightSubgroupR6.mem_rationalM F L d n lam hn hLang W l.val).mp l.property
  let t : LL := ⟨SpecialLinearGroup.toGL l.val * dc, (LL).mul_mem hl
    (SourceLinearSpecialRegularWordR8.correction_mem F L p d n lam hn hLang b k c hc W)⟩
  have hword : word = reg t.val * old := by
    have hm : word = reg (SpecialLinearGroup.toGL l.val) *
        SourceLinearSpecialRegularWordR8.sourceWord F L p d n lam hn hLang b k c hc := by
      apply SemidirectProduct.ext
      · change SpecialLinearGroup.toGL (l.val * y0) = SpecialLinearGroup.toGL l.val *
          StandardLinearRegularActionR8.productAction F (Fin n) p 1 (SpecialLinearGroup.toGL y0)
        rw [map_one, MulAut.one_apply, map_mul]
      · change q = 1 * q
        exact (one_mul q).symm
    rw [hm, SourceLinearSpecialRegularWordR8.sourceWord_eq_regular F L p d n lam hn hLang b k c hc, ← mul_assoc, ← map_mul]
  obtain ⟨hN, x, hx, ho, hg⟩ := corrected_quotient reg (StandardLinearRegularPreferredR8.right F n p) LL old t
    (SemidirectProduct.range_inl_eq_ker_rightHom).symm
    (SourceLinearOrbitRegularIntersectionR8.words_normalize F L p d n lam hn hLang b k c hc b k c hc)
    (SourceLinearOrbitRegularIntersectionR8.words_regular F L p d n lam hn hLang b k c hc b k c hc)
  letI := hN
  have hxword : x.val = word := hx.trans hword.symm
  have hleft : x.val.left = g := congrArg SemidirectProduct.left hxword
  have hxpreferred : x.val = StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) k := by
    rw [hxword]
    rfl
  obtain ⟨A,V,hA,hV,hpsi,hpoint,hscalar⟩ :=
    SourceRegularLeviSchemeDataR36.Linear.exists_scheme_data F L d n lam hn hLang W p B0
  refine ⟨hN,x,hxword,ho,hg,A,V,hA,hV,?_,hpoint,hscalar⟩
  intro h
  simpa only [hleft] using hpsi x b k hxpreferred h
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
  (b : Bool) (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀ x, weight L (inverseFrobenius F L) d n lam
    (c.val * ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x) =
      weight L (inverseFrobenius F L) d n lam x)
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam
local notation "WF" => W ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "LL" => SourceUnitaryRationalSubgroupR6.rationalL F L d n lam hn hLang K hquad e W
local notation "MM" => SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e W
local notation "C0" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "Ext" => StandardUnitaryRegularExtensionR8.Extension F K hquad n p
local notation "reg" => StandardUnitaryRegularExtensionR8.regular F K hquad n p
local notation "old" => SourceUnitaryRegularSourceWordR8.sourceWord F L p d n lam hn b k c hc hLang K hquad e f
local notation "g0" => SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang K hquad e
local notation "y0" => SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e g0
local notation "dc" => SourceUnitarySpecialRegularWordR8.diagonalCorrection F L p d n lam hn hLang K hquad e b k c hc
local notation "B0" => (LL).map reg ⊔ Subgroup.closure ({old,old} : Set Ext)
local notation "H" => ((LL).map reg).subgroupOf B0
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _ => 0)
local notation "U" => SpecialLinearStrictSchemeR6.kernelGroup L (Fin n) WF
local notation "inc" => SpecialLinearStrictSchemeNormalizerR8.conjugateInclusion L (Fin n) WF C0
local notation "q" => StandardUnitaryRegularWordR8.preferred F K hquad p f (if b then 1 else 0) k

include hq in
theorem exists_corrected_action_data (l : MM) :
    let g := toGU F K hquad n (l.val * y0)
    let word := StandardUnitaryRegularWordR8.word F K hquad n p g f (if b then 1 else 0) k
    ∃ hN : (H).Normal, letI := hN
      ∃ x : (B0 : Subgroup Ext), x.val = word ∧
        orderOf (QuotientGroup.mk' H x) = orderOf q ∧
        Subgroup.zpowers (QuotientGroup.mk' H x) = ⊤ ∧
        ∃ (A : H →* Aut G) (V : H →* Aut U),
          (∀ h : H, A h = innerHom L (Fin n) (unitEmbedding e.toRingHom h.val.val.left.val)) ∧
          (∀ h : H, inc ≫ (A h).hom = (V h).hom ≫ inc) ∧
          (∀ h : H, (A h).hom ≫ StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e g b k =
            StandardRegularPrimeSchemeR8.Unitary.morphism F K L hquad n p e g b k ≫
              (A (conjugationAction H x h)).hom) ∧
          (∀ (h : H) (z : standardSU F K hquad n),
            StandardRegularPrimeSchemeR8.Unitary.originalPoint F K L hquad n e z ≫ (A h).hom.hom.hom =
              StandardRegularPrimeSchemeR8.Unitary.originalPoint F K L hquad n e
                (StandardUnitaryRegularExtensionR8.action F K hquad n p h.val.val z)) ∧
          (∀ (h : H) (z : Kˣ), h.val.val.left.val = GeneralLinearGroup.scalar (Fin n) z → A h = 1) := by
  let g := toGU F K hquad n (l.val * y0)
  let word := StandardUnitaryRegularWordR8.word F K hquad n p g f (if b then 1 else 0) k
  have hl : toGU F K hquad n l.val ∈ LL :=
    (SourceUnitaryRationalSubgroupR6.mem_rationalM F L d n lam hn hLang K hquad e W l.val).mp l.property
  let t : LL := ⟨toGU F K hquad n l.val * dc, (LL).mul_mem hl
    (SourceUnitarySpecialRegularWordR8.correction_mem F L p d n lam hn hLang K hquad e b k c hc W)⟩
  have hword : word = reg t.val * old := by
    have hm : word = reg (toGU F K hquad n l.val) *
        SourceUnitarySpecialRegularWordR8.sourceWord F L p d n lam hn hLang K hquad e f b k c hc := by
      apply SemidirectProduct.ext
      · change toGU F K hquad n (l.val * y0) = toGU F K hquad n l.val *
          StandardUnitaryRegularActionR8.regularAction F K hquad n p 1 (toGU F K hquad n y0)
        rw [map_one, MulAut.one_apply, map_mul]
      · change q = 1 * q
        exact (one_mul q).symm
    rw [hm, SourceUnitarySpecialRegularWordR8.sourceWord_eq_regular F L p d n lam hn hLang K hquad e f b k c hc, ← mul_assoc, ← map_mul]
  obtain ⟨hN, x, hx, ho, hg⟩ := corrected_quotient reg (UnitaryRegularRightArithmeticR8.rightHom F K hquad n p) LL old t
    (SemidirectProduct.range_inl_eq_ker_rightHom).symm
    (SourceUnitaryOrbitRegularIntersectionR8.words_normalize F L p d n lam hn hLang K hquad e f hq b k c hc b k c hc)
    (SourceUnitaryOrbitRegularIntersectionR8.words_regular F L p d n lam hn hLang K hquad e f hq b k c hc b k c hc)
  letI := hN
  have hxword : x.val = word := hx.trans hword.symm
  have hleft : x.val.left = g := congrArg SemidirectProduct.left hxword
  have hxpreferred : x.val = StandardUnitaryRegularWordR8.word F K hquad n p x.val.left f (if b then 1 else 0) k := by
    rw [hxword]
    rfl
  obtain ⟨A,V,hA,hV,hpsi,hpoint,hscalar⟩ :=
    SourceRegularLeviSchemeDataR36.Unitary.exists_scheme_data F L d n lam hn hLang K hquad e W p f hq B0
  refine ⟨hN,x,hxword,ho,hg,A,V,hA,hV,?_,hpoint,hscalar⟩
  intro h
  simpa only [hleft] using hpsi x b k hxpreferred h
end Unitary

end Feit.SourceNoGraphCorrectedActionDataR36
