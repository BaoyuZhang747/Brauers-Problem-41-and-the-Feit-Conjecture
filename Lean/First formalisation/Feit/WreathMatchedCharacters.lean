import Feit.WreathTensorRestriction

/-!
# The prescribed ordinary characters on a wreath normal base

The normal base and its lower intersection are identified with the actual
products of the original groups. The corresponding characters are genuine
finite external tensor products, transported through these group equivalences.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Feit.PermutationWreathProduct

variable {G A I : Type*} [Group G] [Group A]
  (a : A →* Equiv.Perm I) (N H : Subgroup G)

/-- The literal tuple group is the embedded normal base subgroup. -/
def baseSubgroupEquiv : (I → N) ≃* baseSubgroup (rho := a) N where
  toFun g := ⟨baseEmbedding (fun i => (g i : G)),
    (baseEmbedding_mem_baseSubgroup N _).mpr (fun i => (g i).property)⟩
  invFun x i := ⟨x.val.left i, ((mem_baseSubgroup_iff N x.val).mp x.property).2 i⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply PermutationWreathProduct.ext
    · rfl
    · exact ((mem_baseSubgroup_iff N x.val).mp x.property).1.symm
  map_mul' g h := by
    apply Subtype.ext
    exact map_mul baseEmbedding _ _

/-- The actual lower intersection is the product of the original intersections. -/
def baseIntersectionEquiv : (I → (N ⊓ H : Subgroup G)) ≃*
    (baseSubgroup (rho := a) N ⊓ coefficientSubgroup H :
      Subgroup (PermutationWreathProduct G a)) where
  toFun g := ⟨baseEmbedding (fun i => (g i : G)),
    (baseEmbedding_mem_baseSubgroup N _).mpr (fun i => (g i).property.1),
    fun i => (g i).property.2⟩
  invFun x i := ⟨x.val.left i,
    ((mem_baseSubgroup_iff N x.val).mp x.property.1).2 i, x.property.2 i⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply PermutationWreathProduct.ext
    · rfl
    · exact ((mem_baseSubgroup_iff N x.val).mp x.property.1).1.symm
  map_mul' g h := by
    apply Subtype.ext
    exact map_mul baseEmbedding _ _

end Feit.PermutationWreathProduct

namespace Feit.WreathMatchedCharacters

open PermutationWreathProduct

variable {G A : Type*} [Group G] [Finite G] [Group A]
  {n : ℕ} (a : A →* Equiv.Perm (Fin n)) (N H : Subgroup G)

/-- The genuine irreducible normal tensor-power character. -/
def upper (θ : OrdinaryIrreducibleCharacter N) :
    OrdinaryIrreducibleCharacter (baseSubgroup (rho := a) N) :=
  (finExternalTensor n (fun _ => N) (fun _ => θ)).pullbackOfEquiv
    (baseSubgroupEquiv a N).symm

/-- The genuine irreducible lower tensor-power character. -/
def lower (α : OrdinaryIrreducibleCharacter (N ⊓ H : Subgroup G)) :
    OrdinaryIrreducibleCharacter (baseSubgroup (rho := a) N ⊓ coefficientSubgroup H :
      Subgroup (PermutationWreathProduct G a)) :=
  (finExternalTensor n (fun _ => (N ⊓ H : Subgroup G)) (fun _ => α)).pullbackOfEquiv
    (baseIntersectionEquiv a N H).symm

theorem upper_character (θ : OrdinaryIrreducibleCharacter N)
    (x : baseSubgroup (rho := a) N) :
    (upper a N θ).character x = ∏ i, θ.character ((baseSubgroupEquiv a N).symm x i) :=
  finExternalTensor_character n (fun _ => N) (fun _ => θ) _

theorem lower_character (α : OrdinaryIrreducibleCharacter (N ⊓ H : Subgroup G))
    (x : (baseSubgroup (rho := a) N ⊓ coefficientSubgroup H :
      Subgroup (PermutationWreathProduct G a))) :
    (lower a N H α).character x =
      ∏ i, α.character ((baseIntersectionEquiv a N H).symm x i) :=
  finExternalTensor_character n (fun _ => (N ⊓ H : Subgroup G)) (fun _ => α) _

theorem upper_field (θ : OrdinaryIrreducibleCharacter N) (hn : 0 < n) :
    (upper a N θ).field = θ.field := by
  unfold upper OrdinaryIrreducibleCharacter.pullbackOfEquiv
  rw [OrdinaryIrreducibleCharacter.pullback_field]
  change characterField _ = _
  have ht : (finExternalTensor n (fun _ => N) (fun _ => θ)).character =
      tensorPowerCharacter θ n := funext (finExternalTensor_character n _ _)
  rw [ht]
  exact characterField_tensorPowerCharacter θ hn

theorem lower_field (α : OrdinaryIrreducibleCharacter (N ⊓ H : Subgroup G))
    (hn : 0 < n) : (lower a N H α).field = α.field := by
  unfold lower OrdinaryIrreducibleCharacter.pullbackOfEquiv
  rw [OrdinaryIrreducibleCharacter.pullback_field]
  change characterField _ = _
  have ht : (finExternalTensor n (fun _ => (N ⊓ H : Subgroup G)) (fun _ => α)).character =
      tensorPowerCharacter α n := funext (finExternalTensor_character n _ _)
  rw [ht]
  exact characterField_tensorPowerCharacter α hn

end Feit.WreathMatchedCharacters
