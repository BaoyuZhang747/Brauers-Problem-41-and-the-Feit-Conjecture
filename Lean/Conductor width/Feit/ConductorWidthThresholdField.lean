import Feit.ConductorWidthThreshold
import Feit.ConductorWidthCyclicFixedField

/-! The cyclic threshold criterion with the manuscript's literal relative
Galois subgroup: the index of U intersected with Gal(F/L_g). -/
noncomputable section
namespace Feit.ConductorWidthTrace
open ConductorWidth
open scoped IsMulCommutative
variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)
attribute [local instance] characterFieldFinite characterFieldAbelian

theorem cyclic_threshold_field_criterion {k : ℕ} (hk : 2 ≤ k)
    (hcount : (characterConductor χ.character).primeFactors.card = 2 ^ k - 1) :
    cyclicWidth χ.character = k ↔
      ∃ U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ),
        BinaryLocalConfiguration χ k U ∧
        ∀ g : G, ((spaceSubgroup U ⊓ (cyclicFieldInside χ g).fixingSubgroup).subgroupOf
          (spaceSubgroup U)).index ≤ 2 := by
  simpa only [power_stabilizer_eq_cyclicRelativeFixingGroup, cyclicRelativeFixingGroup]
    using cyclic_threshold_rigidity χ hk hcount

end Feit.ConductorWidthTrace
