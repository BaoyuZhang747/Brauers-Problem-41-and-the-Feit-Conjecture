import Feit.SL2BruhatCoordinatesR19
import Mathlib.GroupTheory.OrderOfElement

/-! Exact order of the displayed J2 used in the E8 matrix table.
The root/subsystem embedding into the original group remains separate. -/
noncomputable section
namespace Feit.E8JordanTwoOrderR37
open scoped MatrixGroups
set_option Elab.async false

variable {k : Type*} [Field k] (p : ℕ) [CharP k p]

/-- The literal upper Jordan block has order equal to the characteristic. -/
theorem jordan_two_order : orderOf (SL2BruhatCoordinatesR19.upper (1 : k)) = p := by
  calc
    orderOf (SL2BruhatCoordinatesR19.upper (1 : k)) =
        orderOf (SL2BruhatCoordinatesR19.upperHom (Multiplicative.ofAdd (1 : k))) := by
      rw [SL2BruhatCoordinatesR19.upperHom_apply]
      rfl
    _ = addOrderOf (1 : k) := by
      simpa only [SL2BruhatCoordinatesR19.upperHom,
        orderOf_ofAdd_eq_addOrderOf] using
        (orderOf_injective (MatrixNormCarrier.unipotentHom (F := k))
          (MatrixNormCarrier.unipotent_injective (F := k))
          (Multiplicative.ofAdd (1 : k)))
    _ = p := CharP.eq k (CharP.addOrderOf_one k) inferInstance

end Feit.E8JordanTwoOrderR37
