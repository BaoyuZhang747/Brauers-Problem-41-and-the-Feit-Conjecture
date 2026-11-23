import Feit.ComponentWreathInner
import Feit.WreathCoordinateAction

/-! Faithfulness and actual inner elements after the component coordinate change. -/
noncomputable section
namespace Feit.ComponentWreathEmbedding
open Feit.PermutationWreathProduct Feit.UniversalProductCoordinates

universe u
variable {S T I N : Type u} [Group S] [Finite S] [IsSimpleGroup S] [Group T] [Group N]
  [Fintype I] [DecidableEq I]
  (C : UniversalPerfectCentralCover T S) (hna : ∃ x y : S, x*y ≠ y*x)
  (F : (I → T) →* N) (hF : Function.Surjective F)
  (φ : N →* (I → S)) (hc : φ.ker ≤ Subgroup.center N)
  (hcompat : φ.comp F = productProjection C)
  (A : Subgroup (MulAut N)) (u : I → MulAut T)

include hF in
theorem normalized_embedding_injective :
    Function.Injective (normalizedHom (restrictedWreath C hna F φ hc hcompat A) u) := by
  apply (MulAut.conj (baseEmbedding u)⁻¹).injective.comp
  exact (wreathHom_injective C hna F hF φ hc hcompat).comp Subtype.val_injective

variable (hA : ∀ n : N, MulAut.conj n ∈ A)

/-- The inner automorphism from the normalized image of a tuple has precisely
that tuple's coordinatewise inner action, with no residual coordinate change. -/
theorem normalized_embedding_inner (x : I → T) :
    normalizedHom (restrictedWreath C hna F φ hc hcompat A) u
      ⟨MulAut.conj (normalizedCover F u x), hA (normalizedCover F u x)⟩ =
      baseEmbedding (fun i => MulAut.conj (x i)) := by
  apply PermutationWreathProduct.ext
  · funext i
    rw [normalizedHom_left]
    change (u ((wreathHom C hna F φ hc hcompat (MulAut.conj (F (coordinateChange u x)))).right i))⁻¹ *
      (wreathHom C hna F φ hc hcompat (MulAut.conj (F (coordinateChange u x)))).left i * u i = _
    rw [wreathHom_conj_image]
    apply MulEquiv.ext
    intro t
    simp only [baseEmbedding_right, Equiv.Perm.one_apply, baseEmbedding_left,
      coordinateChange_apply, MulAut.mul_apply, MulAut.inv_apply, MulAut.conj_apply,
      map_mul, map_inv, MulEquiv.symm_apply_apply]
  · rw [normalizedHom_right]
    change (wreathHom C hna F φ hc hcompat (MulAut.conj (F (coordinateChange u x)))).right = 1
    rw [wreathHom_conj_image]
    rfl

include hA in
theorem normalized_base_inner_mem_range (x : I → T) :
    baseEmbedding (rho := MonoidHom.id (Equiv.Perm I)) (fun i => MulAut.conj (x i)) ∈
      (normalizedHom (restrictedWreath C hna F φ hc hcompat A) u).range :=
  ⟨⟨MulAut.conj (normalizedCover F u x), hA (normalizedCover F u x)⟩,
    normalized_embedding_inner C hna F φ hc hcompat A u hA x⟩

end Feit.ComponentWreathEmbedding
