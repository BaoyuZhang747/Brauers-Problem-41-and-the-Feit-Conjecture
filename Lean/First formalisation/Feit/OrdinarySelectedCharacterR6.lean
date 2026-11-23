import Feit.OrdinarySelectedExistenceR6

/-! Name the actual selected character already constructed from total
multiplicity one. This fixes its exact source cover before arbitrary other
constituents or coefficient automorphisms are quantified. Neither a chosen
constituent nor a selected multiplicity is supplied. -/

noncomputable section
namespace Feit.OrdinarySelectedCharacterR6
variable {G N U : Type} [Group G] [Group N] [Group U]
  [Finite G] [Finite N] [Finite U]
  (i : N →* G) (j : U →* N) (rho : Irr G) (eta : Irr U)
  (htotal : characterInnerProduct (eta : U → ℂ) ((rho : G → ℂ) ∘ i ∘ j) = 1)

def selected : Irr N :=
  Classical.choose (OrdinarySelectedExistenceR6.exists_pairings_one i j rho eta htotal)

theorem selected_pairings :
    characterInnerProduct (selected i j rho eta htotal : N → ℂ) ((rho : G → ℂ) ∘ i) = 1 ∧
      characterInnerProduct (eta : U → ℂ)
        ((selected i j rho eta htotal : N → ℂ) ∘ j) = 1 :=
  Classical.choose_spec (OrdinarySelectedExistenceR6.exists_pairings_one i j rho eta htotal)

end Feit.OrdinarySelectedCharacterR6
