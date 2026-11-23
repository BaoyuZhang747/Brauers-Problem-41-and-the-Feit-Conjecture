import Feit.EmbeddedPairAutomorphismsR3

/-! Restricting a proved full automorphism pair supplement to the actual
stabilizer of an original irreducible character. Inner automorphisms fix
that original character, so the residual pair automorphism fixes it too.
This is a generic derived implication, not a published input. -/

noncomputable section
namespace Feit.CharacterPairSupplementR3
open SelectorStabilizerGeometryR2 SelectorAutomorphismGeometryR2
open EmbeddedPairAutomorphismsR3

variable {G : Type} [Group G] (U : Subgroup G) (η : Irr U)
    (hfull : InnerProduct (⊤ : Subgroup (MulAut G)) (pairStabilizer U η))

include hfull in
theorem character_innerProduct (χ : Irr G) :
    InnerProduct (automorphisms χ) (lowerAutomorphisms χ U η) := by
  intro α
  obtain ⟨n, β, hα⟩ := hfull ⟨α.val, Subgroup.mem_top _⟩
  have hn : MulAut.conj n ∈ automorphisms χ := inner_le_automorphisms χ ⟨n, rfl⟩
  have hb := (automorphisms χ).mul_mem ((automorphisms χ).inv_mem hn) α.property
  change (MulAut.conj n)⁻¹ * α.val ∈ automorphisms χ at hb
  change α.val = MulAut.conj n * β.val at hα
  rw [hα, inv_mul_cancel_left] at hb
  exact ⟨n, ⟨β.val, ⟨β.property, hb⟩⟩, hα⟩

include hfull in
theorem character_normal_sup_lower (χ : Irr G) :
    normal (automorphisms χ) ⊔ lower (automorphisms χ) (lowerAutomorphisms χ U η) = ⊤ :=
  normal_sup_lower _ _ (inner_le_automorphisms χ) (character_innerProduct U η hfull χ)

end Feit.CharacterPairSupplementR3
