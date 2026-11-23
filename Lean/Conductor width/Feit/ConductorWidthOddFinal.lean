import Feit.ConductorWidthLocalOrder
import Feit.ConductorWidthFieldsGeneration
import Feit.ConductorWidthActionOrbit
import Feit.ConductorWidthOrbitDegree

/-! The odd-conductor conclusion of threshold rigidity, for the original
character: squarefree conductor, full binary Galois group, quadratic values. -/

noncomputable section
namespace Feit.ConductorWidthTrace
open ConductorWidth
open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)
attribute [local instance] characterFieldFinite characterFieldAbelian

theorem odd_threshold_squarefree {k : ℕ} (hk : 2 ≤ k)
    (hcount : (characterConductor χ.character).primeFactors.card ≤ 2 ^ k - 1)
    (hw : width χ.character = k) (hodd : Odd (characterConductor χ.character)) :
    Squarefree (characterConductor χ.character) := by
  apply odd_conductor_squarefree_of_localGroup_order_two χ.hasCyclotomicConductor hodd
  intro p hp hpc
  exact actual_local_card_two χ hk hcount hw
    (hp.mem_primeFactors hpc (conductor_pos χ.hasCyclotomicConductor).ne')

theorem odd_threshold_space_eq_top {k : ℕ} (hk : 2 ≤ k)
    (hcount : (characterConductor χ.character).primeFactors.card ≤ 2 ^ k - 1)
    (hw : width χ.character = k) (hodd : Odd (characterConductor χ.character))
    (U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ))
    (hcontains : ∀ p ∈ (characterConductor χ.character).primeFactors,
      localGroup χ.field p ≤ spaceSubgroup U) : spaceSubgroup U = ⊤ := by
  apply eq_top_of_contains_localGroups_of_squarefree χ.hasCyclotomicConductor
    (odd_threshold_squarefree χ hk hcount hw hodd) (spaceSubgroup U)
  intro p hp hpc
  exact hcontains p (hp.mem_primeFactors hpc (conductor_pos χ.hasCyclotomicConductor).ne')

theorem odd_threshold_value_degree_le_two {k : ℕ} (hk : 2 ≤ k)
    (hcount : (characterConductor χ.character).primeFactors.card ≤ 2 ^ k - 1)
    (hw : width χ.character = k) (hodd : Odd (characterConductor χ.character)) (g : G) :
    Module.finrank ℚ (valueField χ.character g) ≤ 2 := by
  letI := field_finiteDimensional χ.hasCyclotomicConductor
  letI := field_isAbelianGalois χ.hasCyclotomicConductor
  obtain ⟨U, hdim, _, hcontains, _⟩ := actual_local_binary_configuration χ hk hcount hw
  have htop := odd_threshold_space_eq_top χ hk hcount hw hodd U hcontains
  have horbit := range_orbit_card_le_two_of_width_eq_finrank χ (spaceInclusion U)
    hcontains (hw.trans hdim.symm) g
  change Nat.card (MulAction.orbit (spaceSubgroup U) (ConductorWidthGalois.value χ g)) ≤ 2 at horbit
  rw [htop, top_subgroup_orbit_eq] at horbit
  rw [valueField_finrank_eq_orbit_card]
  exact horbit

/-- The literal odd-conductor assertions in the manuscript's final paragraph. -/
theorem odd_threshold_conclusions {k : ℕ} (hk : 2 ≤ k)
    (hcount : (characterConductor χ.character).primeFactors.card ≤ 2 ^ k - 1)
    (hw : width χ.character = k) (hodd : Odd (characterConductor χ.character)) :
    Squarefree (characterConductor χ.character) ∧
      ∃ U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ),
        Module.finrank (ZMod 2) U = k ∧ spaceSubgroup U = ⊤ ∧
          ∀ g : G, Module.finrank ℚ (valueField χ.character g) ≤ 2 := by
  obtain ⟨U, hdim, _, hcontains, _⟩ := actual_local_binary_configuration χ hk hcount hw
  exact ⟨odd_threshold_squarefree χ hk hcount hw hodd, U, hdim,
    odd_threshold_space_eq_top χ hk hcount hw hodd U hcontains,
    odd_threshold_value_degree_le_two χ hk hcount hw hodd⟩

end Feit.ConductorWidthTrace
