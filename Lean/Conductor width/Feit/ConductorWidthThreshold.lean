import Feit.ConductorWidthThresholdConfig
import Feit.ConductorWidthConfiguration
import Feit.ConductorWidthCyclicAction
import Feit.ConductorWidthConverse

/-! Both directions of the threshold rigidity theorem for actual ordinary
irreducible characters. The cyclic criterion uses the stabilizer of every
integer-power value, so no cyclic restriction is replaced by a single value. -/
noncomputable section
namespace Feit.ConductorWidthTrace
open ConductorWidth
open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)
attribute [local instance] characterFieldFinite characterFieldAbelian

theorem threshold_rigidity {k : ℕ} (hk : 2 ≤ k)
    (hcount : (characterConductor χ.character).primeFactors.card = 2 ^ k - 1) :
    width χ.character = k ↔
      ∃ U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ),
        BinaryLocalConfiguration χ k U ∧
        ∀ g : G, Nat.card (MulAction.orbit (spaceSubgroup U)
          (ConductorWidthGalois.value χ g)) ≤ 2 := by
  constructor
  · intro hw
    obtain ⟨U, hdim, e, he⟩ := actual_local_binary_configuration_equiv χ hk hcount.le hw
    have hconfig : BinaryLocalConfiguration χ k U :=
      ⟨hdim, fun p hp => actual_local_card_two χ hk hcount.le hw hp, e, he⟩
    refine ⟨U, hconfig, ?_⟩
    exact range_orbit_card_le_two_of_width_eq_finrank χ (spaceInclusion U)
      (hconfig.contains χ) (hw.trans hdim.symm)
  · rintro ⟨U, hconfig, horbit⟩
    apply Nat.le_antisymm (width_le_threshold χ hcount)
    rw [← hconfig.1]
    apply finrank_le_width_of_binary_orbits χ (spaceInclusion U) (hconfig.pattern χ)
    intro g
    rw [galois_orbit_eq_range_orbit]
    exact horbit g

theorem cyclic_threshold_rigidity {k : ℕ} (hk : 2 ≤ k)
    (hcount : (characterConductor χ.character).primeFactors.card = 2 ^ k - 1) :
    cyclicWidth χ.character = k ↔
      ∃ U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ),
        BinaryLocalConfiguration χ k U ∧
        ∀ g : G, (MulAction.stabilizer (spaceSubgroup U)
          (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j))).index ≤ 2 := by
  constructor
  · intro hw
    obtain ⟨U, hdim, e, he⟩ :=
      actual_local_binary_configuration_of_cyclicWidth χ hk hcount.le hw
    have hconfig : BinaryLocalConfiguration χ k U :=
      ⟨hdim, fun p hp => actual_local_card_two_of_cyclicWidth χ hk hcount.le hw hp, e, he⟩
    refine ⟨U, hconfig, ?_⟩
    exact range_power_stabilizer_index_le_two_of_cyclicWidth_eq_finrank χ (spaceInclusion U)
      (hconfig.contains χ) (hw.trans hdim.symm)
  · rintro ⟨U, hconfig, hindex⟩
    apply Nat.le_antisymm
      ((cyclicWidth_le_width χ.character χ.hasCyclotomicConductor).trans
        (width_le_threshold χ hcount))
    rw [← hconfig.1]
    apply finrank_le_cyclicWidth_of_binary_orbits χ (spaceInclusion U) (hconfig.pattern χ)
    intro g
    rw [galois_family_orbit_eq_range_orbit]
    have h := hindex g
    rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq] at h
    exact h

end Feit.ConductorWidthTrace
