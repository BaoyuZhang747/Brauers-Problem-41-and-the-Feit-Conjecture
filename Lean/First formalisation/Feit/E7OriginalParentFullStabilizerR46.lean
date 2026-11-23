import Feit.E7RationalParentInvarianceR43
import Feit.E7CoverFullStabilizerR43
import Feit.OuterActions

/-! Exact full stabilizer of the original restriction/inflation of a field
fixed adjoint parent. The parent class function gives invariance under the
literal diagonal group; the field generator and actual semidirect product
give invariance under the whole ambient. Its surjective conjugation action
and the same universal cover then give the full automorphism stabilizer.
This is the restriction step used by order-four (ii), without a stabilizer
conclusion as input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OriginalParentFullStabilizerR46

variable {A N : Type} [Group A] [Group N]

theorem original_parent_full_stabilizer
    (D S : Subgroup A) [D.Normal] [S.Normal] (hSD : S ≤ D)
    (phi : A) (hsplit : D.IsComplement' (Subgroup.zpowers phi))
    (parent : Irr D) (hfield : ∀ d : D, parent (MulAut.conjNormal phi d) = parent d)
    (rho : OrdinaryIrreducibleCharacter S)
    (hRestriction : ∀ s : S, parent (Subgroup.inclusion hSD s) = rho.character s)
    (hfull : Function.Surjective (conjugationAction S))
    (coverN : UniversalPerfectCentralCover N S) (hS : Subgroup.center S = ⊥)
    (theta : OrdinaryIrreducibleCharacter N)
    (hInflate : ∀ n, theta.character n = rho.character (coverN.projection n)) :
    theta.automorphismStabilizer = ⊤ := by
  have hParent := E7RationalParentInvarianceR43.ambient_fixed D phi hsplit parent hfield
  have hrho : rho.automorphismStabilizer = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨g, rfl⟩ := hfull a
    intro s
    rw [← hRestriction, ← hRestriction]
    exact hParent g (Subgroup.inclusion hSD s)
  have hmap := E7CoverFullStabilizerR43.stabilizer_map_lift coverN hS theta rho hInflate
  rw [hrho, Subgroup.map_top_of_surjective coverN.automorphismLift
    (E7CoverFullStabilizerR43.automorphismLift_surjective coverN hS)] at hmap
  exact hmap.symm

end Feit.E7OriginalParentFullStabilizerR46
