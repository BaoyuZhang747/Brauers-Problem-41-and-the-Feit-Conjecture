import Feit.ConductorWidthInvolutionCharacter

/-! The ordinary coordinate realization of the prescribed extension retains
the original irreducible restriction. This is needed by actual code products. -/

noncomputable section
namespace Feit.ConductorWidthInvolutionExtension
open Representation

variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (φ : C2 →* MulAut G) (ρ : Representation ℂ G V)
  (T : Module.End ℂ V) (hT : T * T = 1)
  (hcov : ∀ g : G, T * ρ g = ρ (φ generator g) * T)
  (hρ : IsIrreducible ρ)

theorem ordinary_restriction_irreducible :
    IsIrreducible ((ordinary φ ρ T hT hcov hρ).representation.comp
      (SemidirectProduct.inl : G →* G ⋊[φ] C2)) := by
  letI := hρ
  apply MatchedTensorNormal.isIrreducible_of_character_eq ρ _
  funext g
  exact (ordinary_inl φ ρ T hT hcov hρ g).symm

end Feit.ConductorWidthInvolutionExtension
