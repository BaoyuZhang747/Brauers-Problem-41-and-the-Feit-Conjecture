import Feit.DeterminantRestrictionPacketsR5
import Feit.CharacterTwistRestrictionR3

/-! Equal actual restriction packets through a cyclic quotient give an actual
determinant twist and equality of the restricted character functions. This
strengthens source parameter normalization beyond constituent-set equality. -/

noncomputable section
namespace Feit.OrdinaryCyclicPacketRestrictionR6

variable {G H A : Type} [Group G] [Group H] [Group A]
  [Finite G] [Finite H] [IsCyclic A]
  (δ : G →* A) (j : H →* G) (hj : Function.Injective j)
  (hker : δ.ker = j.range) (hsurj : Function.Surjective δ)
  (ρ σ : Irr G)

include hj hker hsurj in
theorem exists_twist_restriction_eq
    (hp : {θ : Irr H | Irr.LiesAbove j θ ρ} = {θ : Irr H | Irr.LiesAbove j θ σ}) :
    ∃ ell : A →* ℂˣ, σ = ρ.twist (ell.comp δ) ∧
      ((σ : G → ℂ) ∘ j) = ((ρ : G → ℂ) ∘ j) := by
  obtain ⟨ell, he⟩ := (DeterminantRestrictionPacketsR5.packets_eq_iff_determinant_twist
    δ j hj hker hsurj ρ σ).mp hp
  refine ⟨ell, he, ?_⟩
  rw [he]
  apply CharacterTwistRestrictionR3.irr_character_comp
  intro x
  have hx : j x ∈ δ.ker := by rw [hker]; exact ⟨x, rfl⟩
  exact hx

end Feit.OrdinaryCyclicPacketRestrictionR6
