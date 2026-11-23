import Feit.E8A4OriginalNormalizerQuotientR50

/-! The original factor isometry may give either glue orientation. After
the actual lattice identification, its SAME turn acts as the canonical turn
or its inverse. Both yield the same original normalizer conclusions; the
original representative is retained in the generator and order statements. -/
noncomputable section
namespace Feit.E8A4OriginalNormalizerOrientationR50
open TypeA4PairGlueLatticeR20 TypeA4PairQuarterTurnR20
open E8A4OriginalNormalizerActionR50 E8A4OriginalNormalizerQuotientR50

variable {G : Type*} [Group G] (X T : Subgroup G)
  (S : Source (intersectionKernel X T))
  (hadjust : ∀ n : G, n ∈ Subgroup.normalizer (X : Set G) →
    ∃ x ∈ X, x * n ∈ Subgroup.normalizer (T : Set G))

include hadjust in
theorem original_positive_generator (w : intersection X T)
    (hw : S.rootAction w = quarterTurn.toEquiv) :
    Subgroup.zpowers (QuotientGroup.mk' (normalizerKernel X)
      ⟨w.val, w.property.1⟩) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨n, rfl⟩ := original_every_representative_generates X T S hadjust w hw y
  exact Subgroup.npow_mem_zpowers _ n

include hadjust in
/-- The result is about the given w, including when its normalized action
is the inverse canonical turn. No choice of a replacement generator occurs. -/
theorem original_both_orientations (w : intersection X T)
    (hw : S.rootAction w = quarterTurn.toEquiv ∨
      S.rootAction w = quarterTurn.toEquiv⁻¹) :
    Nat.card ((Subgroup.normalizer (X : Set G)) ⧸ normalizerKernel X) = 4 ∧
    IsCyclic ((Subgroup.normalizer (X : Set G)) ⧸ normalizerKernel X) ∧
    orderOf (QuotientGroup.mk' (normalizerKernel X) ⟨w.val, w.property.1⟩) = 4 ∧
    Subgroup.zpowers (QuotientGroup.mk' (normalizerKernel X)
      ⟨w.val, w.property.1⟩) = ⊤ := by
  rcases hw with hw | hw
  · exact ⟨original_normalizer_card X T S hadjust w hw,
      original_normalizer_cyclic X T S hadjust w hw,
      original_every_representative_order X T S hadjust w hw,
      original_positive_generator X T S hadjust w hw⟩
  · have hi : S.rootAction w⁻¹ = quarterTurn.toEquiv := by
      rw [map_inv, hw, inv_inv]
    refine ⟨original_normalizer_card X T S hadjust w⁻¹ hi,
      original_normalizer_cyclic X T S hadjust w⁻¹ hi, ?_, ?_⟩
    · have h := original_every_representative_order X T S hadjust w⁻¹ hi
      change orderOf (QuotientGroup.mk' (normalizerKernel X)
        ((⟨w.val, w.property.1⟩ : Subgroup.normalizer (X : Set G))⁻¹)) = 4 at h
      simpa only [map_inv, orderOf_inv] using h
    · have h := original_positive_generator X T S hadjust w⁻¹ hi
      change Subgroup.zpowers (QuotientGroup.mk' (normalizerKernel X)
        ((⟨w.val, w.property.1⟩ : Subgroup.normalizer (X : Set G))⁻¹)) = ⊤ at h
      simpa only [map_inv, Subgroup.zpowers_inv] using h

set_option pp.maxSteps 20000 in
#check original_positive_generator
set_option pp.maxSteps 20000 in
#check original_both_orientations
end Feit.E8A4OriginalNormalizerOrientationR50
