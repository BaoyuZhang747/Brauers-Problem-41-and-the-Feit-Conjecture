import Feit.FiniteCyclicInnerAction
import Feit.BrauerRealisation

/-! The trivial-outer-action branch with the original group and its center.
The cyclic-carrier construction is specialized to the identity generator.
The upper character is the original rational irreducible; the lower subgroup
is exactly the center, and its character is rational. The only external input
is the existing precise published Brauer realization for the original group.
-/

noncomputable section
namespace Feit.RationalInnerMatchedPairR2
open FiniteCyclicCarrier

variable {G : Type*} [Group G] [Finite G]
  (ρ : OrdinaryIrreducibleCharacter G)

omit [Finite G] in
theorem identity_power : ∀ j : ℕ, ∀ hj : (1 : G) ^ j ∈ Subgroup.center G,
    (1 : ℂˣ) ^ j = ρ.centralCharacter ⟨(1 : G) ^ j, hj⟩ := by
  intro j hj
  have h : (⟨(1 : G) ^ j, hj⟩ : Subgroup.center G) = 1 := by ext; simp
  calc
    (1 : ℂˣ) ^ j = 1 := one_pow j
    _ = ρ.centralCharacter 1 := (map_one _).symm
    _ = ρ.centralCharacter ⟨(1 : G) ^ j, hj⟩ := congrArg ρ.centralCharacter h.symm

omit [Finite G] in
@[simp] theorem identity_carrier : carrier (Subgroup.center G) (1 : G) = Subgroup.center G := by
  simp [carrier]

omit [Finite G] in
theorem central_value_field (hrational : ρ.field = ⊥) :
    valueField (Subgroup.center G) ρ.centralCharacter 1 = ⊥ := by
  apply le_antisymm _ bot_le
  apply sup_le
  · apply characterField_le_iff.mpr
    intro z
    simpa only [hrational] using ρ.centralCharacter_mem_field z
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact IntermediateField.one_mem _

variable (hrational : ρ.field = ⊥) (hproper : Subgroup.center G < ⊤)
  (hBrauer : BrauerRealisationInput G)

/-- One fixed actual coefficient model is selected before all automorphisms. -/
def realization : CyclotomicMatchedPairRealization G ρ (innerAutomorphisms G) :=
  FiniteCyclicInnerAction.realization ρ 1 1 (identity_power ρ)
    (hBrauer.realise ρ).representation (hBrauer.realise ρ).affords
    (by simpa only [identity_carrier] using hproper)
    (by rw [hrational]; exact bot_le)

@[simp] theorem realization_lower :
    (realization ρ hrational hproper hBrauer).lower = Subgroup.center G :=
  identity_carrier

@[simp] theorem realization_lower_field :
    (realization ρ hrational hproper hBrauer).pair.alpha.field = ⊥ := by
  exact (FiniteCyclicInnerAction.realization_alpha_field ρ 1 1 (identity_power ρ)
    (hBrauer.realise ρ).representation (hBrauer.realise ρ).affords
    (by simpa only [identity_carrier] using hproper)
    (by rw [hrational]; exact bot_le)).trans (central_value_field ρ hrational)

include hrational hproper hBrauer in
theorem exists_realization :
    ∃ D : CyclotomicMatchedPairRealization G ρ (innerAutomorphisms G),
      D.pair.alpha.field = ⊥ :=
  ⟨realization ρ hrational hproper hBrauer,
    realization_lower_field ρ hrational hproper hBrauer⟩

end Feit.RationalInnerMatchedPairR2
