import Feit.VirtualFiberProduct
import Feit.ExternalTensor
import Feit.CharacterTransport

/-!
# The genuine tensor-with-dual representation on the fibre product

The representation in `exc:virtual-determinant` is constructed explicitly.
Irreducibility of its normal restriction is derived from irreducibility of
the two given normal restrictions, rather than supplied as a new premise.
-/

noncomputable section
open scoped TensorProduct
namespace Feit.VirtualFiberProduct

section Dual
variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Duality preserves the actual self character pairing. -/
theorem dual_self_pairing (ρ : Representation ℂ G V) :
    characterInnerProduct ρ.dual.character ρ.dual.character =
      characterInnerProduct ρ.character ρ.character := by
  classical
  unfold characterInnerProduct
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [Representation.char_dual, Representation.char_dual, inv_inv, mul_comm]

/-- The actual contragredient of an ordinary irreducible representation is irreducible. -/
theorem dual_irreducible (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ] :
    Representation.IsIrreducible ρ.dual := by
  let : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  let : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  apply irreducible_of_finrank_intertwining_self_eq_one
  have hp := dual_self_pairing ρ
  rw [characterInnerProduct_eq_finrank, characterInnerProduct_eq_finrank] at hp
  have hρ : Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 1 :=
    Representation.IsIrreducible.finrank_intertwiningMap_self ρ
  rw [hρ] at hp
  exact_mod_cast hp

end Dual

variable {A B E V W : Type*} [Group A] [Group B] [Group E]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (πA : A →* E) (πB : B →* E)
variable (X0 : Representation ℂ A V) (Y : Representation ℂ B W)

/-- The source's W = X0 tensor dual(Y), restricted to the literal fibre product. -/
def tensorRepresentation : Representation ℂ (Ambient πA πB) (V ⊗[ℂ] Module.Dual ℂ W) :=
  (externalTensor X0 Y.dual).comp (subgroup πA πB).subtype

theorem tensorRepresentation_tmul (d : Ambient πA πB) (v : V) (f : Module.Dual ℂ W) :
    tensorRepresentation πA πB X0 Y d (v ⊗ₜ[ℂ] f) =
      X0 d.val.1 v ⊗ₜ[ℂ] Y.dual d.val.2 f := rfl

/-- Pulling the normal restriction back through the actual product isomorphism
gives exactly the external tensor of the two normal representations. -/
theorem tensorRepresentation_normal_comp :
    ((tensorRepresentation πA πB X0 Y).comp (normal πA πB).subtype).comp
        (normalEquiv πA πB).toMonoidHom =
      externalTensor (X0.comp πA.ker.subtype) (Representation.dual (Y.comp πB.ker.subtype)) := rfl

variable [Finite A] [Finite B] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- The normal product acts irreducibly on this genuinely constructed tensor. -/
theorem tensorRepresentation_normal_irreducible
    [Representation.IsIrreducible (X0.comp πA.ker.subtype)]
    [Representation.IsIrreducible (Y.comp πB.ker.subtype)] :
    Representation.IsIrreducible ((tensorRepresentation πA πB X0 Y).comp
      (normal πA πB).subtype) := by
  have := dual_irreducible (Y.comp πB.ker.subtype)
  have he := externalTensor_irreducible (X0.comp πA.ker.subtype) (Representation.dual (Y.comp πB.ker.subtype))
  rw [← tensorRepresentation_normal_comp πA πB X0 Y] at he
  exact (isIrreducible_comp_iff_of_surjective _ (normalEquiv πA πB).toMonoidHom
    (normalEquiv πA πB).surjective).mp he

omit [Finite A] [Finite B] in
/-- The literal trace of the constructed tensor uses inverse values of Y,
the exact dual-character identity before complex conjugation is identified. -/
theorem tensorRepresentation_character (d : Ambient πA πB) :
    (tensorRepresentation πA πB X0 Y).character d =
      X0.character d.val.1 * Y.character d.val.2⁻¹ := by
  change (externalTensor X0 Y.dual).character d.val = _
  simp only [externalTensor_character, Representation.char_dual]

omit [Finite A] [Finite B] in
theorem tensorRepresentation_normal_character (x : πA.ker × πB.ker) :
    (tensorRepresentation πA πB X0 Y).character (normalInclusion πA πB x) =
      Representation.character (X0.comp πA.ker.subtype) x.1 *
        Representation.character (Y.comp πB.ker.subtype) x.2⁻¹ :=
  tensorRepresentation_character πA πB X0 Y _

end Feit.VirtualFiberProduct
