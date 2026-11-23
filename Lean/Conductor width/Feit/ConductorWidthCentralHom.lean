import Feit.ConductorWidthCentralNorm
import Feit.ConductorWidthCentralTrace
import Feit.VirtualFiberProductTransport
import Feit.OrdinaryVirtualExpansionR2

/-! Actual central components indexed on the original central group, transported
through an injective homomorphism. Multiplicity is the coefficient of the
genuine restricted representation, not a supplied characterhood certificate. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthCentralHom
open Representation IsotypicStabilizerTraceR2 VirtualFiberProduct
open ConductorWidthCentralComponent

variable {G H V : Type} [Group G] [Finite G] [Group H] [Finite H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V) (f : H →* G) (hf : Function.Injective f)
  (hcentral : f.range ≤ Subgroup.center G)

def imageIrr (η : Irr H) : Irr f.range := pullbackIrr (MonoidHom.ofInjective hf).symm η

@[simp] theorem imageIrr_apply (η : Irr H) (z : H) :
    imageIrr f hf η (MonoidHom.ofInjective hf z) = η z := by
  simp [imageIrr]

@[simp] theorem imageIrr_degree (η : Irr H) : (imageIrr f hf η).degree = η.degree := by
  simp [imageIrr]

theorem imageIrr_injective : Function.Injective (imageIrr f hf) := by
  intro η ψ h
  apply Irr.ext
  intro z
  have he := congrArg (fun χ : Irr f.range => χ (MonoidHom.ofInjective hf z)) h
  simpa only [imageIrr_apply] using he

include hcentral in
theorem rank_eq_coefficient (η : Irr H) (hη : η.degree = 1) :
    (Module.finrank ℂ (space ρ f.range (imageIrr f hf η)) : ℤ) =
      OrdinaryVirtualExpansionR2.character (ρ.comp f) η := by
  have ht := linear_finrank_space_eq_pairing ρ f.range hcentral (imageIrr f hf η)
    (by simpa only [imageIrr_degree] using hη)
  have hp := pairing_comp_equiv (MonoidHom.ofInjective hf)
    (imageIrr f hf η : f.range → ℂ) (ρ.character ∘ f.range.subtype)
  have hl : (fun z : H => imageIrr f hf η (MonoidHom.ofInjective hf z)) = (η : H → ℂ) :=
    funext (imageIrr_apply f hf η)
  have hr : (fun z : H => (ρ.character ∘ f.range.subtype) (MonoidHom.ofInjective hf z)) =
      Representation.character (ρ.comp f) := rfl
  rw [hl, hr] at hp
  have hc := OrdinaryVirtualExpansionR2.coefficient_pairing (ρ.comp f) η
  exact_mod_cast ht.trans (hp.symm.trans hc.symm)

local instance : Fintype (Irr H) := Fintype.ofFinite _

variable (hlinear : ∀ η : Irr H, η.degree = 1)
  (hpositive : ∀ η : Irr H, 0 < OrdinaryVirtualExpansionR2.character (ρ.comp f) η)
  (hnorm : characterInnerProduct ρ.character ρ.character = (Nat.card (Irr H) : ℂ))

include hcentral hlinear hpositive in
theorem image_rank_positive (η : Irr H) :
    0 < Module.finrank ℂ (space ρ f.range (imageIrr f hf η)) := by
  have hp := hpositive η
  rw [← rank_eq_coefficient ρ f hf hcentral η (hlinear η)] at hp
  exact_mod_cast hp

def ordinary (η : Irr H) : OrdinaryIrreducibleCharacter G :=
  ConductorWidthCentralComponent.ordinary ρ f.range hcentral
    (imageIrr f hf) (imageIrr_injective f hf)
    (fun η => by simpa only [imageIrr_degree] using hlinear η)
    (image_rank_positive ρ f hf hcentral hlinear hpositive)
    (by simpa only [Nat.card_eq_fintype_card] using hnorm) η

theorem ordinary_degree (η : Irr H) :
    ((ordinary ρ f hf hcentral hlinear hpositive hnorm η).degree : ℤ) =
      OrdinaryVirtualExpansionR2.character (ρ.comp f) η :=
  rank_eq_coefficient ρ f hf hcentral η (hlinear η)

theorem ordinary_character (η : Irr H) :
    (ordinary ρ f hf hcentral hlinear hpositive hnorm η).character =
      (component ρ f.range hcentral (imageIrr f hf η)).character :=
  ConductorWidthCentralComponent.ordinary_character _ _ _ _ _ _ _ _ _

end Feit.ConductorWidthCentralHom
