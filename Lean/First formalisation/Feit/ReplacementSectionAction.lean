import Feit.ReplacementSectionEquiv
import Feit.ChiefQuotientAction

/-! Computation and conjugation formulas for the actual replacement
chief-section isomorphism. These permit transitivity to be transported
without an assumed equivariance property of a chosen isomorphism. -/

noncomputable section
namespace Feit.ReplacementQuotients

variable {G A : Type*} [Group G] [Group A]

/-- Embed an actual section into the ambient quotient. -/
def ambientSectionEmbedding (H N : Subgroup G) [N.Normal] :
    H ⧸ N.subgroupOf H →* G ⧸ N :=
  (H.map (QuotientGroup.mk' N)).subtype.comp (subgroupImageQuotientEquiv H N).toMonoidHom

theorem ambientSectionEmbedding_injective (H N : Subgroup G) [N.Normal] :
    Function.Injective (ambientSectionEmbedding H N) :=
  Subtype.val_injective.comp (subgroupImageQuotientEquiv H N).injective

@[simp] theorem ambientSectionEmbedding_mk (H N : Subgroup G) [N.Normal] (h : H) :
    ambientSectionEmbedding H N (QuotientGroup.mk' (N.subgroupOf H) h) =
      QuotientGroup.mk' N (h : G) := rfl

theorem ambientSectionEmbedding_conjugation (H N : Subgroup G) [H.Normal] [N.Normal]
    (g : G) (x : H ⧸ N.subgroupOf H) :
    ambientSectionEmbedding H N (ChiefQuotient.action H N g x) =
      QuotientGroup.mk' N g * ambientSectionEmbedding H N x * (QuotientGroup.mk' N g)⁻¹ := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf H) x
  rw [ChiefQuotient.action_mk, ambientSectionEmbedding_mk, ambientSectionEmbedding_mk]
  change QuotientGroup.mk' N (g * (h : G) * g⁻¹) = _
  simp only [map_mul, map_inv]

variable (Z₀ : Subgroup G) [Z₀.Normal] (Z : Subgroup A) [Z.Normal]
  (e : A ⧸ Z ≃* G ⧸ Z₀) (L₀ : Subgroup G) [L₀.Normal]

local notation "L" => correspondingSubgroup Z₀ Z e L₀

/-- The section isomorphism has exactly the prescribed ambient quotient map. -/
theorem correspondingSectionEquiv_ambient (x : L ⧸ Z.subgroupOf L) :
    ambientSectionEmbedding L₀ Z₀ (correspondingSectionEquiv Z₀ Z e L₀ x) =
      e (ambientSectionEmbedding L Z x) := by
  obtain ⟨l, rfl⟩ := QuotientGroup.mk'_surjective (Z.subgroupOf L) x
  rw [ambientSectionEmbedding_mk]
  change ((subgroupImageQuotientEquiv L₀ Z₀)
    ((subgroupImageQuotientEquiv L₀ Z₀).symm (sectionMap Z₀ Z e L₀ l)) : G ⧸ Z₀) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

/-- Every original conjugating element has an actual replacement element
with the corresponding coset; this follows from quotient surjectivity. -/
theorem exists_matching_replacement_element (g : G) :
    ∃ a : A, e (QuotientGroup.mk' Z a) = QuotientGroup.mk' Z₀ g := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective Z (e.symm (QuotientGroup.mk' Z₀ g))
  exact ⟨a, by rw [ha, e.apply_symm_apply]⟩

/-- Actual conjugation is intertwined whenever the two elements correspond
in the published ambient quotient isomorphism. -/
theorem correspondingSectionEquiv_conjugation (a : A) (g : G)
    (hag : e (QuotientGroup.mk' Z a) = QuotientGroup.mk' Z₀ g)
    (x : L ⧸ Z.subgroupOf L) :
    correspondingSectionEquiv Z₀ Z e L₀ (ChiefQuotient.action L Z a x) =
      ChiefQuotient.action L₀ Z₀ g (correspondingSectionEquiv Z₀ Z e L₀ x) := by
  apply ambientSectionEmbedding_injective L₀ Z₀
  rw [correspondingSectionEquiv_ambient, ambientSectionEmbedding_conjugation,
    map_mul, map_mul, map_inv, hag, ambientSectionEmbedding_conjugation,
    correspondingSectionEquiv_ambient]

end Feit.ReplacementQuotients
