import Feit.BKNTRestrictedGeometryR51

/-! Literal lower-inertia coordinates in the same original BKNT comparison.
The lower ordinary inertia is exactly H intersected with upper ordinary
inertia, by the original sigma=1 stabilizer equality. -/
noncomputable section
namespace Feit.BKNTLowerInertiaCoordinatesR51
open BKNT BKNTOrdinaryInertiaR51

variable {G : Type*} [Group G] [Finite G]
  {N H : Subgroup G} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N}
  {φ : OrdinaryIrreducibleCharacter (N.subgroupOf H)}
  (D : GaloisDominance N H θ φ)

def lowerToUpper : inertia (N.subgroupOf H) φ →* inertia N θ where
  toFun k := ⟨k.val.val, (mem_inertia_iff N θ k.val.val).mpr
    ((D.stabilizers k.val 1).mpr
      ((mem_inertia_iff (N.subgroupOf H) φ k.val).mp k.property))⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def lowerEquiv : inertia (N.subgroupOf H) φ ≃*
    BKNTRestrictedGeometryR51.lower N H θ where
  toFun k := ⟨lowerToUpper D k, k.val.property⟩
  invFun k := ⟨⟨k.val.val, k.property⟩,
    (mem_inertia_iff (N.subgroupOf H) φ ⟨k.val.val, k.property⟩).mpr
      ((D.stabilizers ⟨k.val.val, k.property⟩ 1).mp
        ((mem_inertia_iff N θ k.val.val).mp k.val.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem lowerToUpper_val (k : inertia (N.subgroupOf H) φ) :
    (lowerToUpper D k).val = k.val.val := rfl

theorem lowerEquiv_normal (n : N.subgroupOf H) :
    (lowerEquiv D ⟨n.val, normal_le_inertia (N.subgroupOf H) φ n.property⟩).val.val =
      n.val.val := rfl

theorem lowerEquiv_symm_val (k : BKNTRestrictedGeometryR51.lower N H θ) :
    ((lowerEquiv D).symm k).val = (⟨k.val.val, k.property⟩ : H) := rfl

end Feit.BKNTLowerInertiaCoordinatesR51

run_cmd do
  for n in [``Feit.BKNTLowerInertiaCoordinatesR51.lowerToUpper_val,
      ``Feit.BKNTLowerInertiaCoordinatesR51.lowerEquiv_normal,
      ``Feit.BKNTLowerInertiaCoordinatesR51.lowerEquiv_symm_val] do
    match ← Lean.getConstInfo n with
    | .thmInfo _ => Lean.logInfo m!"FEIT_EXPORT {n}"
    | _ => throwError "Not a theorem: {n}"
