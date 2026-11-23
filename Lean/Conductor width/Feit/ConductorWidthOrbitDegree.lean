import Feit.ConductorWidthTraceField
import Feit.ConductorWidthGalois
import Feit.ConductorWidthBasic
import Feit.ConductorWidthFields
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The literal degree of an individual value equals its full Galois orbit. -/

noncomputable section
namespace Feit.ConductorWidth

theorem top_subgroup_orbit_eq {A X : Type*} [Group A] [MulAction A X] (x : X) :
    MulAction.orbit (⊤ : Subgroup A) x = MulAction.orbit A x := by
  ext y
  rw [MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.val, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨⟨a, Subgroup.mem_top a⟩, ha⟩

theorem adjoin_finrank_eq_orbit_card {F E : Type*} [Field F] [Field E]
    [Algebra F E] [IsGalois F E] (x : E) :
    Module.finrank F (IntermediateField.adjoin F ({x} : Set E)) =
      Nat.card (MulAction.orbit (E ≃ₐ[F] E) x) := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,
    ConductorWidthTraceField.fixingSubgroup_adjoin_singleton]
  exact (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (E ≃ₐ[F] E) x)).symm

end Feit.ConductorWidth

namespace Feit.ConductorWidthTrace
open ConductorWidth

theorem valueField_finrank_eq_orbit_card
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G) (g : G) :
    Module.finrank ℚ (valueField χ.character g) =
      Nat.card (MulAction.orbit (χ.field ≃ₐ[ℚ] χ.field) (ConductorWidthGalois.value χ g)) := by
  letI := field_finiteDimensional χ.hasCyclotomicConductor
  letI := field_isAbelianGalois χ.hasCyclotomicConductor
  let K := IntermediateField.adjoin ℚ ({ConductorWidthGalois.value χ g} : Set χ.field)
  have hK : IntermediateField.lift K = valueField χ.character g :=
    IntermediateField.lift_adjoin_simple ℚ χ.field (ConductorWidthGalois.value χ g)
  rw [← hK, ← (IntermediateField.liftAlgEquiv K).toLinearEquiv.finrank_eq]
  exact adjoin_finrank_eq_orbit_card (ConductorWidthGalois.value χ g)

end Feit.ConductorWidthTrace
