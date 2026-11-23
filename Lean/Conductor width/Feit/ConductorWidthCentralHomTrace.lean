import Feit.ConductorWidthCentralHom

/-! Literal original-group averaging formula for the actual irreducible
central components constructed by norm saturation. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthCentralHom
open Representation ConductorWidthCentralComponent

variable {G H V : Type} [Group G] [Finite G] [Group H] [Finite H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V) (f : H →* G) (hf : Function.Injective f)
  (hcentral : f.range ≤ Subgroup.center G)
  (hlinear : ∀ η : Irr H, η.degree = 1)
  (hpositive : ∀ η : Irr H, 0 < OrdinaryVirtualExpansionR2.character (ρ.comp f) η)
  (hnorm : characterInnerProduct ρ.character ρ.character = (Nat.card (Irr H) : ℂ))

local instance : Fintype H := Fintype.ofFinite H
local instance : Fintype f.range := Fintype.ofFinite _

theorem ordinary_formula (η : Irr H) (g : G) :
    (ordinary ρ f hf hcentral hlinear hpositive hnorm η).character g =
      (Nat.card H : ℂ)⁻¹ * ∑ z : H, η z⁻¹ * ρ.character (g * f z) := by
  rw [ordinary_character, linear_character_formula _ _ _ _
    (by simpa only [imageIrr_degree] using hlinear η)]
  have hc : Nat.card f.range = Nat.card H :=
    Nat.card_congr (MonoidHom.ofInjective hf).toEquiv.symm
  rw [hc]
  congr 1
  calc
    _ = ∑ z : H, imageIrr f hf η ((MonoidHom.ofInjective hf z)⁻¹) *
        ρ.character (g * (MonoidHom.ofInjective hf z).val) :=
      (Equiv.sum_comp (MonoidHom.ofInjective hf).toEquiv _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← map_inv, imageIrr_apply]
      rfl

end Feit.ConductorWidthCentralHom
