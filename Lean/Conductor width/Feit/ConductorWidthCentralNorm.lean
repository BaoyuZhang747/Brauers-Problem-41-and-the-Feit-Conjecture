import Feit.ConductorWidthCentralComponent
import Feit.ConductorWidthSplitNorm
import Feit.OrdinaryCoordinates

/-! Distinct, nonzero literal central-character components are all genuine
irreducibles when their number equals the actual ambient character norm. -/

noncomputable section
namespace Feit.ConductorWidthCentralComponent
open Representation IsotypicStabilizerTraceR2

variable {G V I : Type} [Group G] [Finite G] [Fintype I]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V) (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G)
  (η : I → Irr Z) (hinj : Function.Injective η) (hlinear : ∀ i, (η i).degree = 1)
  (hocc : ∀ i, 0 < Module.finrank ℂ (space ρ Z (η i)))
  (hnorm : characterInnerProduct ρ.character ρ.character = (Fintype.card I : ℂ))

include hinj hlinear hocc hnorm

theorem component_irreducible_of_norm : ∀ i, IsIrreducible (component ρ Z hZ (η i)) := by
  letI : ∀ i, Nontrivial (space ρ Z (η i)) := fun i => Module.nontrivial_of_finrank_pos (hocc i)
  exact ConductorWidthSplitNorm.irreducible_of_norm_eq_card ρ
    (fun i => component ρ Z hZ (η i))
    (fun i => inclusion ρ Z hZ (η i)) (fun i => projection ρ Z hZ (η i))
    (fun i v => projection_inclusion ρ Z hZ (η i) v)
    (fun i j hij v => projection_inclusion_other ρ Z hZ (η i) (η j)
      (hlinear i) (hlinear j) (fun he => hij (hinj he)) v) hnorm

def ordinary (i : I) : OrdinaryIrreducibleCharacter G :=
  .ofRepresentation (component ρ Z hZ (η i))
    (component_irreducible_of_norm ρ Z hZ η hinj hlinear hocc hnorm i)

theorem ordinary_character (i : I) :
    (ordinary ρ Z hZ η hinj hlinear hocc hnorm i).character =
      (component ρ Z hZ (η i)).character :=
  OrdinaryIrreducibleCharacter.ofRepresentation_character _ _

theorem ordinary_degree (i : I) :
    (ordinary ρ Z hZ η hinj hlinear hocc hnorm i).degree =
      Module.finrank ℂ (space ρ Z (η i)) := rfl

end Feit.ConductorWidthCentralComponent
