import Feit.CoprimeMultiplicitySourceGeometryR2
import Feit.VirtualDiagonalKernels
import Feit.VirtualFiberProductSource
import Feit.OrdinaryRealization

/-! Literal source coordinates for red:odd-multiplicity-duality:
Delta = A fiber_(A/N) H, N0 = N times (N intersect H), and the actual
irreducible normal character chi times the contragredient of beta. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace Feit.OddDualityFiberGeometryR2

variable {A : Type} [Group A] (N H : Subgroup A) [N.Normal]

abbrev Ambient := VirtualDiagonalCentralizer.Ambient N H
abbrev projection : Ambient N H →* A ⧸ N :=
  VirtualFiberProduct.projection (QuotientGroup.mk' N)
    (VirtualDiagonalCentralizer.subgroupProjection N H)
abbrev normal : Subgroup (Ambient N H) := (projection N H).ker

/-- The literal original intersection coordinates, with no abstract substitute
for M. -/
def normalEquiv : (N × (N ⊓ H : Subgroup A)) ≃* normal N H :=
  ((MulEquiv.refl N).prodCongr
    (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N H).symm).trans
    (VirtualDiagonalCentralizer.normalProductEquiv N H)

def normalInclusion : (N × (N ⊓ H : Subgroup A)) →* Ambient N H :=
  (normal N H).subtype.comp (normalEquiv N H).toMonoidHom

theorem normalInclusion_injective : Function.Injective (normalInclusion N H) :=
  Subtype.val_injective.comp (normalEquiv N H).injective

@[simp] theorem normalInclusion_fst (x : N × (N ⊓ H : Subgroup A)) :
    (normalInclusion N H x).val.1 = x.1.val := rfl

@[simp] theorem normalInclusion_snd (x : N × (N ⊓ H : Subgroup A)) :
    (normalInclusion N H x).val.2.val = x.2.val := rfl

theorem normalInclusion_range : (normalInclusion N H).range = normal N H := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact (normalEquiv N H x).property
  · intro hg
    obtain ⟨x, hx⟩ := (normalEquiv N H).surjective ⟨g, hg⟩
    exact ⟨x, congrArg Subtype.val hx⟩

theorem projection_surjective (hcover : N ⊔ H = ⊤) :
    Function.Surjective (projection N H) :=
  VirtualFiberProduct.projection_surjective _ _ (QuotientGroup.mk'_surjective N)
    (VirtualDiagonalCentralizer.subgroupProjection_surjective N H hcover)

def quotientEquiv (hcover : N ⊔ H = ⊤) : (Ambient N H ⧸ normal N H) ≃* A ⧸ N :=
  QuotientGroup.quotientKerEquivOfSurjective (projection N H) (projection_surjective N H hcover)

@[simp] theorem quotientEquiv_mk (hcover : N ⊔ H = ⊤) (g : Ambient N H) :
    quotientEquiv N H hcover (QuotientGroup.mk' (normal N H) g) = projection N H g := rfl

variable [Finite A] (χ : Irr N) (β : Irr (N ⊓ H : Subgroup A))

/-- The actual external tensor representation on the literal normal product. -/
def productRepresentation := externalTensor χ.realization.representation
  β.realization.representation.dual

omit [N.Normal] in
theorem productRepresentation_irreducible :
    Representation.IsIrreducible (productRepresentation N H χ β) := by
  let : Representation.IsIrreducible χ.realization.representation := χ.realization.irreducible
  let : Representation.IsIrreducible β.realization.representation := β.realization.irreducible
  let := VirtualFiberProduct.dual_irreducible β.realization.representation
  exact externalTensor_irreducible _ _

/-- The character is constructed from the irreducible actual tensor. -/
def productCharacter : Irr (N × (N ⊓ H : Subgroup A)) := by
  let := productRepresentation_irreducible N H χ β
  exact Irr.ofOrdinary (ordinaryRealization (productRepresentation N H χ β))

omit [N.Normal] in
theorem productCharacter_apply (x : N × (N ⊓ H : Subgroup A)) :
    productCharacter N H χ β x = χ x.1 * β x.2⁻¹ := by
  let := productRepresentation_irreducible N H χ β
  change (ordinaryRealization (productRepresentation N H χ β)).character x = _
  rw [ordinaryRealization_character]
  change (externalTensor χ.realization.representation β.realization.representation.dual).character x = _
  rw [externalTensor_character]
  change χ.realization.representation.character x.1 *
    β.realization.representation.dual.character x.2 = _
  rw [Representation.char_dual]
  exact congrArg₂ (· * ·) (congrFun χ.realization_character _) (congrFun β.realization_character _)

/-- theta on the literal normal subgroup, transported through the proved
original N times M equivalence. -/
def theta : Irr (normal N H) :=
  VirtualFiberProduct.pullbackIrr (normalEquiv N H).symm (productCharacter N H χ β)

theorem theta_apply (x : normal N H) :
    theta N H χ β x = χ ((normalEquiv N H).symm x).1 *
      star (β ((normalEquiv N H).symm x).2) := by
  rw [theta, VirtualFiberProduct.pullbackIrr_apply, productCharacter_apply,
    VirtualFiberProduct.irr_inv]

@[simp] theorem theta_normalEquiv (x : N × (N ⊓ H : Subgroup A)) :
    theta N H χ β (normalEquiv N H x) = χ x.1 * star (β x.2) := by
  rw [theta_apply, MulEquiv.symm_apply_apply]

/-- The source field inclusion supplies exactly the normal character field
needed by the generic coefficient-return construction. -/
theorem theta_field_le (hfields : χ.field ≤ β.field) :
    (theta N H χ β).field ≤ β.field := by
  apply characterField_le_iff.mpr
  intro x
  rw [theta, VirtualFiberProduct.pullbackIrr_apply, productCharacter_apply]
  exact IntermediateField.mul_mem _ (hfields (mem_characterField _ _))
    (mem_characterField _ _)

end Feit.OddDualityFiberGeometryR2

