import Feit.ConductorWidthCyclicAction

/-! # The power-family stabilizer is Gal(F/L_g) on the original field

The internal field is the restriction of the literal complex field generated
by all integral powers of g. Its lift is proved equal to that original field.
The relative subgroup includes the manuscript's intersection with U explicitly.
-/

noncomputable section
namespace Feit.ConductorWidthTrace
open ConductorWidth
variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)

def cyclicFieldInside (g : G) : IntermediateField ℚ χ.field :=
  IntermediateField.restrict (cyclicValueField_le χ.character g)

theorem lift_cyclicFieldInside (g : G) :
    IntermediateField.lift (cyclicFieldInside χ g) = cyclicValueField χ.character g :=
  IntermediateField.lift_restrict _

set_option backward.isDefEq.respectTransparency false in
theorem cyclicFieldInside_eq_adjoin (g : G) :
    cyclicFieldInside χ g = IntermediateField.adjoin ℚ
      (Set.range (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j))) := by
  apply IntermediateField.lift_injective χ.field
  rw [lift_cyclicFieldInside, IntermediateField.lift_adjoin, ← Set.range_comp]
  rfl

theorem cyclicFieldInside_fixingSubgroup (g : G) :
    (cyclicFieldInside χ g).fixingSubgroup =
      MulAction.stabilizer (χ.field ≃ₐ[ℚ] χ.field)
        (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j)) := by
  rw [cyclicFieldInside_eq_adjoin]
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff, MulAction.mem_stabilizer_iff]
  simpa [AlgEquiv.smul_def, funext_iff] using
    (IntermediateField.forall_mem_adjoin_smul_eq_self_iff
      (F := ℚ) (E := χ.field)
      (S := Set.range (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j)))
      (M := χ.field ≃ₐ[ℚ] χ.field) σ)

def cyclicRelativeFixingGroup (U : Subgroup (χ.field ≃ₐ[ℚ] χ.field)) (g : G) :
    Subgroup U :=
  (U ⊓ (cyclicFieldInside χ g).fixingSubgroup).subgroupOf U

theorem power_stabilizer_eq_cyclicRelativeFixingGroup
    (U : Subgroup (χ.field ≃ₐ[ℚ] χ.field)) (g : G) :
    MulAction.stabilizer U (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j)) =
      cyclicRelativeFixingGroup χ U g := by
  unfold cyclicRelativeFixingGroup
  rw [cyclicFieldInside_fixingSubgroup]
  ext σ
  change σ • (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j)) =
      (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j)) ↔
    (σ : χ.field ≃ₐ[ℚ] χ.field) ∈ U ∧
      (σ : χ.field ≃ₐ[ℚ] χ.field) •
        (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j)) =
        (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j))
  exact ⟨fun h => ⟨σ.property, h⟩, fun h => h.2⟩

theorem cyclicRelativeFixingGroup_index_eq_orbit_card
    (U : Subgroup (χ.field ≃ₐ[ℚ] χ.field)) (g : G) :
    (cyclicRelativeFixingGroup χ U g).index =
      Nat.card (MulAction.orbit U
        (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j))) := by
  rw [← power_stabilizer_eq_cyclicRelativeFixingGroup, MulAction.index_stabilizer,
    Nat.card_coe_set_eq]

theorem relative_fixing_index_le_two_of_cyclicWidth_eq_finrank
    {V : Type*} [AddCommGroup V] [Module Code.F₂ V] [FiniteDimensional Code.F₂ V]
    (h : Multiplicative V →* (χ.field ≃ₐ[ℚ] χ.field))
    (hcontains : ∀ p ∈ (characterConductor χ.character).primeFactors,
      localGroup χ.field p ≤ h.range)
    (hwidth : cyclicWidth χ.character = Module.finrank Code.F₂ V) (g : G) :
    (cyclicRelativeFixingGroup χ h.range g).index ≤ 2 := by
  rw [← power_stabilizer_eq_cyclicRelativeFixingGroup]
  exact range_power_stabilizer_index_le_two_of_cyclicWidth_eq_finrank
    χ h hcontains hwidth g

end Feit.ConductorWidthTrace
