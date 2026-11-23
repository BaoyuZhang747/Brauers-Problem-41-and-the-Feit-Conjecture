import Feit.ComponentWreathEmbedding
import Feit.SimpleProductInner
import Feit.UniversalCoverActions

/-! Actual inner automorphisms in the component wreath embedding. -/
noncomputable section
namespace Feit.ComponentWreathEmbedding
open Feit.SimpleProductAutomorphisms Feit.UniversalProductCoordinates

universe u
variable {S T I N : Type u} [Group S] [Finite S] [IsSimpleGroup S] [Group T] [Group N]
  [Fintype I] [DecidableEq I]
  (C : UniversalPerfectCentralCover T S) (hna : ∃ x y : S, x*y ≠ y*x)
  (F : (I → T) →* N) (hF : Function.Surjective F)
  (φ : N →* (I → S)) (hc : φ.ker ≤ Subgroup.center N)
  (hcompat : φ.comp F = productProjection C)

/-- Quotient descent sends actual inner automorphisms to the corresponding quotient inners. -/
theorem quotientAction_conj (n : N) :
    quotientAction C hna F φ hc hcompat (MulAut.conj n) = MulAut.conj (φ n) := by
  apply MulEquiv.ext
  intro s
  obtain ⟨x,rfl⟩ := quotient_surjective C F φ hcompat s
  rw [quotientAction_projection]
  simp only [MulAut.conj_apply, map_mul, map_inv]

/-- Conjugation by the image of a tuple has exactly its coordinatewise inner automorphisms. -/
theorem wreathHom_conj_image (t : I → T) :
    wreathHom C hna F φ hc hcompat (MulAut.conj (F t)) =
      PermutationWreathProduct.baseEmbedding
        (rho := MonoidHom.id (Equiv.Perm I)) (fun i => MulAut.conj (t i)) := by
  apply PermutationWreathProduct.ext
  · funext i
    change C.automorphismLift (componentAut
      (quotientAction C hna F φ hc hcompat (MulAut.conj (F t))) i) = MulAut.conj (t i)
    rw [quotientAction_conj, componentAut_conj hna]
    have hpi : φ (F t) i = C.projection (t i) :=
      congrArg (fun f : (I → T) →* (I → S) => f t i) hcompat
    rw [hpi]
    exact C.automorphismLift_conj (t i)
  · change permutation hna (quotientAction C hna F φ hc hcompat (MulAut.conj (F t))) = 1
    rw [quotientAction_conj, permutation_conj]

include hF in
/-- Every actual inner automorphism has trivial coordinate permutation. -/
theorem wreathHom_conj_right (n : N) :
    (wreathHom C hna F φ hc hcompat (MulAut.conj n)).right = 1 := by
  obtain ⟨t,rfl⟩ := hF n
  rw [wreathHom_conj_image]
  rfl

variable (A : Subgroup (MulAut N)) (hA : ∀ n : N, MulAut.conj n ∈ A)

/-- Restrict the actual wreath embedding to the given automorphism subgroup. -/
def restrictedWreath : A →* PermutationWreathProduct (MulAut T) (MonoidHom.id (Equiv.Perm I)) :=
  (wreathHom C hna F φ hc hcompat).comp A.subtype

include hA in
/-- Every tuple of literal inner cover automorphisms occurs in the restricted wreath image. -/
theorem base_inner_mem_range (t : I → T) :
    PermutationWreathProduct.baseEmbedding (rho := MonoidHom.id (Equiv.Perm I))
        (fun i => MulAut.conj (t i)) ∈ (restrictedWreath C hna F φ hc hcompat A).range :=
  ⟨⟨MulAut.conj (F t), hA (F t)⟩, wreathHom_conj_image C hna F φ hc hcompat t⟩

include hA in
/-- The whole coefficientwise inner subgroup is contained in the actual restricted image. -/
theorem base_of_inner_mem_range (g : I → MulAut T) (hg : ∀ i, g i ∈ innerAutomorphisms T) :
    PermutationWreathProduct.baseEmbedding (rho := MonoidHom.id (Equiv.Perm I)) g ∈
      (restrictedWreath C hna F φ hc hcompat A).range := by
  choose t ht using hg
  have hg' : (fun i => MulAut.conj (t i)) = g := funext ht
  rw [← hg']
  exact base_inner_mem_range C hna F φ hc hcompat A hA t

end Feit.ComponentWreathEmbedding
