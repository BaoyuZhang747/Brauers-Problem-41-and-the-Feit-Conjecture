import Feit.E8RealOddOriginalActorCoordinatesR50
import Feit.E8RealOddOriginalFieldRestrictionR51
import Feit.E8RealOddOriginalReturnFamilyR51
import Feit.ComponentSourceCondition

/-! The actual character on the GIVEN actor preimage and its literal lower
intersection. Upper invariance is exactly the original outer stabilizer
hypothesis. Lower invariance follows from the same integer-power return
family and the derived inner-times-field word; it is not a source input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8RealOddOriginalActorCharactersR51
open E8RealOddOriginalActorCoordinatesR50

variable {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
  (hnonabelian : ¬ IsMulCommutative S)
  (E0 : Subgroup (MulAut S ⧸ innerAutomorphisms S))
  (chi : OrdinaryIrreducibleCharacter S)
  (hE0 : E0 ≤ chi.automorphismStabilizer.map (outerAutomorphismMap S))

include hE0 in
theorem original_actor_stabilizes : actor E0 ≤ chi.automorphismStabilizer :=
  (chi.outer_subgroup_le_stabilizer_image_iff E0).mp hE0

include hE0 in
theorem original_upper_invariance (a : actor E0) (x : normal E0) :
    (chi.pullbackOfEquiv (normalEquiv hnonabelian E0)).character
        (conjugationAction (normal E0) a x) =
      (chi.pullbackOfEquiv (normalEquiv hnonabelian E0)).character x := by
  change chi.character (normalEquiv hnonabelian E0
    (conjugationAction (normal E0) a x)) = _
  rw [original_normal_action]
  exact original_actor_stabilizes E0 chi hE0 a.property _

variable (M : Subgroup S) (phi : MulAut S)
  (hstable : ∀ s, phi s ∈ M ↔ s ∈ M)
  (f : ℕ) (horder : orderOf (outerAutomorphismMap S phi) = f)
  (n : S) (hn : n ∈ M) (hpower : phi ^ f = MulAut.conj n)
  (lambda : OrdinaryIrreducibleCharacter M)
  (hreturns : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (j : ℤ),
    (∀ g, sigma (chi.closureCharacter g) = chi.closureCharacter ((phi ^ j) g)) ↔
      ∀ x, sigma (lambda.closureCharacter x) = lambda.closureCharacter
        ((InductionTransport.subgroupEquiv phi M M hstable ^ j) x))

include hE0 hreturns in
theorem original_lower_invariance (a : lower M phi E0)
    (x : (normal E0).subgroupOf (lower M phi E0)) :
    (lambda.pullbackOfEquiv
      (lowerEquiv hnonabelian E0 M phi hstable f horder n hn hpower)).character
        (conjugationAction ((normal E0).subgroupOf (lower M phi E0)) a x) =
      (lambda.pullbackOfEquiv
        (lowerEquiv hnonabelian E0 M phi hstable f horder n hn hpower)).character x := by
  let eM := lowerEquiv hnonabelian E0 M phi hstable f horder n hn hpower
  let phiM : MulAut M := InductionTransport.subgroupEquiv phi M M hstable
  obtain ⟨m, z, hz, hw⟩ := original_lower_action_word hnonabelian E0 M phi
    hstable f horder n hn hpower a
  have hphi : phi ^ z ∈ actor E0 := by
    change outerAutomorphismMap S (phi ^ z) ∈ E0
    simpa only [map_zpow] using hz
  have hu : ∀ s, chi.character ((phi ^ z) s) = chi.character s :=
    original_actor_stabilizes E0 chi hE0 hphi
  have hl : ∀ y, lambda.character ((phiM ^ z) y) = lambda.character y :=
    (E8RealOddOriginalReturnFamilyR51.original_field_power_fixedness
      chi lambda phi phiM hreturns z).mp hu
  have he : eM (conjugationAction ((normal E0).subgroupOf (lower M phi E0)) a x) =
      m * (phiM ^ z) (eM x) * m⁻¹ := by
    apply Subtype.ext
    change ((eM (conjugationAction ((normal E0).subgroupOf (lower M phi E0)) a x) : M) : S) =
      (m : S) * (((phiM ^ z) (eM x) : M) : S) * (m : S)⁻¹
    rw [E8RealOddOriginalFieldRestrictionR51.original_field_power_square]
    exact hw x
  change lambda.character (eM
    (conjugationAction ((normal E0).subgroupOf (lower M phi E0)) a x)) =
      lambda.character (eM x)
  rw [he, lambda.character_conj]
  exact hl (eM x)

include hreturns in
theorem original_pulled_real_fields
    (hreal : ∀ g, closureConjugation (chi.closureCharacter g) = chi.closureCharacter g) :
    (lambda.pullbackOfEquiv
      (lowerEquiv hnonabelian E0 M phi hstable f horder n hn hpower)).field =
        (chi.pullbackOfEquiv (normalEquiv hnonabelian E0)).field ∧
    (∀ x, star ((chi.pullbackOfEquiv (normalEquiv hnonabelian E0)).character x) =
      (chi.pullbackOfEquiv (normalEquiv hnonabelian E0)).character x) ∧
    ∀ x, star ((lambda.pullbackOfEquiv
      (lowerEquiv hnonabelian E0 M phi hstable f horder n hn hpower)).character x) =
      (lambda.pullbackOfEquiv
        (lowerEquiv hnonabelian E0 M phi hstable f horder n hn hpower)).character x := by
  obtain ⟨hf, _, hu, hl⟩ :=
    E8RealOddOriginalReturnFamilyR51.original_field_equality_and_reality chi lambda phi
      (InductionTransport.subgroupEquiv phi M M hstable) hreturns hreal
  refine ⟨?_, fun x => hu _, fun x => hl _⟩
  exact (lambda.pullback_field _ _).trans (hf.trans (chi.pullback_field _ _).symm)

set_option pp.maxSteps 20000 in
#check original_actor_stabilizes
set_option pp.maxSteps 20000 in
#check original_upper_invariance
set_option pp.maxSteps 20000 in
#check original_lower_invariance
set_option pp.maxSteps 20000 in
#check original_pulled_real_fields
end Feit.E8RealOddOriginalActorCharactersR51
