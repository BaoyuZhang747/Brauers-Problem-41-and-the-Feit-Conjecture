import Feit.FiniteCyclicMatching
import Feit.FiniteCyclicReturnKernel
import Feit.TwoElementLinearCharacters

/-! The order-two criterion fin:cyclic-pair. The generator test is derived
from the source field equality, using the exact kernels of both returns.
No equality of returns is an input. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteCyclicMatching

open FiniteCyclicCarrier FiniteCyclicReturnKernel

variable {E : Type*} [Group E] [Finite E] (T : Subgroup E) [T.Normal]
  (hZT : Subgroup.centralizer (T : Set E) ≤ T)
  (ρ : OrdinaryIrreducibleCharacter T)
  (X : CharacterExtensions T (Irr.ofOrdinary ρ))
  {r : ℕ} (R : Representation cyclotomicClosure E (Fin r → cyclotomicClosure))
  (hR : ∀ e : E, (R.character e : ℂ) = X e)
  (h : E) (c : ℂˣ)
  (hpower : ∀ j : ℕ, ∀ hj : h ^ j ∈ Subgroup.centralizer (T : Set E),
    c ^ j = FiniteCyclicCentralCharacter.line T hZT ρ ⟨h ^ j, hj⟩)
  (hρ : ρ.field ≤ baseField T hZT ρ h c) (hE : BrauerRealisationInput E)

theorem generatorTest_of_order_two
    (hgen : Subgroup.zpowers (QuotientGroup.mk' T h) = ⊤)
    (horder : orderOf (QuotientGroup.mk' T h) = 2)
    (hfield : baseField T hZT ρ h c ⊔ X.val.field =
      valueField (Subgroup.centralizer (T : Set E))
        (FiniteCyclicCentralCharacter.line T hZT ρ) c) :
    GeneratorTest T hZT ρ X R hR h c hpower hρ hE := by
  intro σ
  let K := baseField T hZT ρ h c
  let hK := base_le_closure T hZT ρ X R hR h c hpower
  let ν := FiniteCyclicCentralCharacter.line T hZT ρ
  let Y := carrierLine T hZT ρ X R hR h c hpower
  let ℓ := CyclicNormExtensionReturns.returnLine T (Irr.ofOrdinary ρ) X K hK hρ hE σ
  have hfix : FixesFieldInCyclotomicClosure K σ.val :=
    (fixesFieldInCyclotomicClosure_iff hK σ.val).mpr
      ((IntermediateField.mem_fixingSubgroup_iff _ _).mp σ.property)
  have hν : LinearCharacterGalois.coefficient σ.val ν = ν :=
    coefficient_fixed_of_field (Subgroup.centralizer (T : Set E)) ν K le_sup_left σ.val hfix
  have hXclosure : X.val.field ≤ cyclotomicClosure := by
    rw [← X.val.realization_field]
    exact X.val.realization.hasCyclotomicConductor.le_closure
  have hfields : FixesFieldInCyclotomicClosure X.val.field σ.val ↔
      FixesFieldInCyclotomicClosure
        (valueField (Subgroup.centralizer (T : Set E)) ν c) σ.val := by
    rw [← hfield]
    rw [fixes_sup_iff K X.val.field hK hXclosure σ.val]
    exact ⟨fun hx => ⟨hfix, hx⟩, fun hx => hx.2⟩
  have hk : ℓ (QuotientGroup.mk' T h) = 1 ↔
      generatorRatio T hZT ρ X R hR h c hpower σ.val = 1 := by
    rw [← line_eq_one_iff_generator (QuotientGroup.mk' T h) hgen ℓ]
    rw [returnLine_eq_one_iff T (Irr.ofOrdinary ρ) X K hK hρ hE σ]
    exact hfields.trans
      (rootRatio_eq_one_iff (Subgroup.centralizer (T : Set E)) h ν c
        (FiniteCyclicCentralCharacter.line_invariant T hZT ρ R
          (normal_trace T ρ X R hR) h) hpower σ.val hν).symm
  have hl : ℓ (QuotientGroup.mk' T h) ^ 2 = 1 := by
    rw [← map_pow, ← horder, pow_orderOf_eq_one, map_one]
  have hr : generatorRatio T hZT ρ X R hR h c hpower σ.val ^ 2 = 1 := by
    let v : cyclotomicClosure := LinearCharacterGalois.closure Y
      (generator (Subgroup.centralizer (T : Set E)) h)
    have hv : (v : ℂ) = (c : ℂ) := by
      rw [LinearCharacterGalois.closure_coe]
      exact congrArg (fun z : ℂˣ => (z : ℂ)) (line_generator _ _ _ _ _ _)
    have hvK : ((v ^ 2 : cyclotomicClosure) : ℂ) ∈ K := by
      rw [IntermediateField.coe_pow, hv]
      change (c : ℂ) ^ 2 ∈ valueField _ ν (c ^ orderOf (QuotientGroup.mk' T h))
      rw [horder]
      exact (show IntermediateField.adjoin ℚ {((c ^ 2 : ℂˣ) : ℂ)} ≤
        valueField _ ν (c ^ 2) from le_sup_right)
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
    have hs := congrArg (fun z : cyclotomicClosure => (z : ℂ)) (hfix (v ^ 2) hvK)
    rw [map_pow, IntermediateField.coe_pow, IntermediateField.coe_pow, hv] at hs
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, generatorRatio_coe, Units.val_one, div_pow]
    change (σ.val v : ℂ) ^ 2 / (c : ℂ) ^ 2 = 1
    rw [hs, div_self (pow_ne_zero _ c.ne_zero)]
  exact TwoElementLinearCharacters.units_eq_of_trivial_iff _ _ hl hr hk

include hρ hE in
/-- The source order-two pair, retaining the original representation. -/
theorem exists_matched_pair_of_order_two
    (hgen : Subgroup.zpowers (QuotientGroup.mk' T h) = ⊤)
    (horder : orderOf (QuotientGroup.mk' T h) = 2)
    (hproper : carrier (Subgroup.centralizer (T : Set E)) (h ^ 2) < T)
    (hfield : baseField T hZT ρ h c ⊔ X.val.field =
      valueField (Subgroup.centralizer (T : Set E))
        (FiniteCyclicCentralCharacter.line T hZT ρ) c) :
    ∃ P : CyclotomicMatchedPairData T (carrier (Subgroup.centralizer (T : Set E)) h)
      ρ (conjugationImage T),
      P.alpha = alpha T (Subgroup.centralizer (T : Set E)) h
        (carrierLine T hZT ρ X R hR h c hpower) ∧
      P.alpha.field = baseField T hZT ρ h c ∧
      P.upperDimension = r ∧ HEq P.upper R ∧ P.lowerDimension = 1 ∧
      HEq P.lower (CyclotomicLinearCharacter.representation
        (carrierLine T hZT ρ X R hR h c hpower)) ∧
      T ⊓ carrier (Subgroup.centralizer (T : Set E)) h =
        carrier (Subgroup.centralizer (T : Set E)) (h ^ 2) := by
  have hp : carrier (Subgroup.centralizer (T : Set E))
      (h ^ orderOf (QuotientGroup.mk' T h)) < T := by simpa only [horder] using hproper
  simpa only [horder] using exists_matched_pair T hZT ρ X R hR h c hpower hρ hE hgen hp
    (generatorTest_of_order_two T hZT ρ X R hR h c hpower hρ hE hgen horder hfield)

omit [Finite E] in
theorem quotient_generator_of_index_two (hindex : Nat.card (E ⧸ T) = 2) (hout : h ∉ T) :
    Subgroup.zpowers (QuotientGroup.mk' T h) = ⊤ := by
  have hne : QuotientGroup.mk' T h ≠ 1 := fun he => hout ((QuotientGroup.eq_one_iff h).mp he)
  obtain ⟨q, _, hq⟩ := (Nat.card_eq_two_iff' (1 : E ⧸ T)).mp hindex
  apply top_unique
  intro x _
  by_cases hx : x = 1
  · rw [hx]; exact Subgroup.one_mem _
  · rw [hq x hx, ← hq (QuotientGroup.mk' T h) hne]
    exact Subgroup.mem_zpowers _

include hρ hE in
/-- The literal index-two source hypotheses imply the generator and order
conditions; neither is an additional assumption in this endpoint. -/
theorem exists_matched_pair_of_index_two
    (hindex : Nat.card (E ⧸ T) = 2) (hout : h ∉ T)
    (hproper : carrier (Subgroup.centralizer (T : Set E)) (h ^ 2) < T)
    (hfield : baseField T hZT ρ h c ⊔ X.val.field =
      valueField (Subgroup.centralizer (T : Set E))
        (FiniteCyclicCentralCharacter.line T hZT ρ) c) :
    ∃ P : CyclotomicMatchedPairData T (carrier (Subgroup.centralizer (T : Set E)) h)
      ρ (conjugationImage T),
      P.alpha = alpha T (Subgroup.centralizer (T : Set E)) h
        (carrierLine T hZT ρ X R hR h c hpower) ∧
      P.alpha.field = baseField T hZT ρ h c ∧
      P.upperDimension = r ∧ HEq P.upper R ∧ P.lowerDimension = 1 ∧
      HEq P.lower (CyclotomicLinearCharacter.representation
        (carrierLine T hZT ρ X R hR h c hpower)) ∧
      T ⊓ carrier (Subgroup.centralizer (T : Set E)) h =
        carrier (Subgroup.centralizer (T : Set E)) (h ^ 2) := by
  have hg := quotient_generator_of_index_two T h hindex hout
  have ho : orderOf (QuotientGroup.mk' T h) = 2 :=
    (orderOf_eq_card_of_zpowers_eq_top hg).trans hindex
  exact exists_matched_pair_of_order_two T hZT ρ X R hR h c hpower hρ hE
    hg ho hproper hfield

end Feit.FiniteCyclicMatching
