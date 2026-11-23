import Feit.CentralCharacter
import Feit.CentralInertiaInduction

/-!
# Checked implications supporting the manuscript review

The cyclicity assumption on the central subgroup in `red:normal-base` follows
from its faithful ordinary irreducible character. Faithfulness here is literal
injectivity of the retained representation. These implications identify an
optional explanatory redundancy; they do not prove the normal-base lemma.
-/

noncomputable section

namespace Feit.ReviewRedundancies

variable {G : Type*} [Group G] [Finite G]

/-- A faithful ordinary irreducible has cyclic center. -/
theorem center_isCyclic_of_faithful (χ : OrdinaryIrreducibleCharacter G)
    (hfaithful : Function.Injective χ.representation) : IsCyclic (Subgroup.center G) := by
  let : IsCyclic χ.centralCharacter.range := linearCharacter_range_cyclic χ.centralCharacter
  apply isCyclic_of_injective χ.centralCharacter.rangeRestrict
  intro x y h
  apply Subtype.ext
  apply hfaithful
  have he : χ.centralCharacter x = χ.centralCharacter y := congrArg Subtype.val h
  rw [χ.representation_center x, χ.representation_center y, he]

/-- A finite commutative group with a faithful ordinary irreducible is cyclic. -/
theorem isCyclic_of_faithful_irreducible [IsMulCommutative G]
    (χ : OrdinaryIrreducibleCharacter G)
    (hfaithful : Function.Injective χ.representation) : IsCyclic G := by
  let : IsCyclic (Subgroup.center G) := center_isCyclic_of_faithful χ hfaithful
  let f : G →* Subgroup.center G :=
    { toFun := fun g => ⟨g, by rw [Subgroup.center_eq_top]; trivial⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  apply isCyclic_of_injective f
  intro x y h
  exact congrArg Subtype.val h

/-- The literal central-inclusion and faithful-character hypotheses of
`red:normal-base` already imply cyclicity; it is not a further requirement. -/
theorem central_subgroup_isCyclic_of_faithful
    (H C : Subgroup G) (hCH : C ≤ H)
    (hcentral : ∀ c : C, Subgroup.inclusion hCH c ∈ Subgroup.center H)
    (ν : OrdinaryIrreducibleCharacter C)
    (hfaithful : Function.Injective ν.representation) : IsCyclic C := by
  let : IsMulCommutative C := isMulCommutative_of_central_inclusion H C hCH hcentral
  exact isCyclic_of_faithful_irreducible ν hfaithful

end Feit.ReviewRedundancies
