import Feit.WreathQuotientReturns
import Feit.WreathTensorTrace

/-!
# Finite coordinates, trace and scalar action of the coefficient wreath tensor

All identities hold over the given coefficient field. In particular they apply
to the concrete cyclotomic closure without an extension of automorphisms to ℂ.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators TensorProduct

namespace Feit.WreathTensor

variable {K G A I κ : Type*} [Field K] [Group G] [Group A]
  [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]
  (a : A →* Equiv.Perm I) (R : Representation K G (κ → K))

/-- The actual wreath tensor action in `Fin dimension` coordinates. -/
def finRepresentation : Representation K (PermutationWreathProduct G a)
    (Fin (Fintype.card (I → κ)) → K) :=
  CoordinateReturns.finRepresentation (coordinateRepresentation a R)

/-- Both coordinate changes are genuine representation equivalences. -/
def finRepresentationEquiv : Representation.Equiv (representation a R) (finRepresentation a R) :=
  (coordinateRepresentationEquiv a R).trans
    (CoordinateReturns.reindexRepresentationEquiv (Fintype.equivFin (I → κ))
      (coordinateRepresentation a R))

theorem finRepresentation_character : (finRepresentation a R).character =
    (representation a R).character :=
  (Representation.char_iso (finRepresentationEquiv a R)).symm

theorem finRepresentation_character_base (g : I → G) :
    (finRepresentation a R).character (PermutationWreathProduct.baseEmbedding g) =
      ∏ i, R.character (g i) := by
  rw [finRepresentation_character, character_base]

/-- Scalar operators on all factors act by their product on the complete tensor. -/
theorem representation_base_scalar (g : I → G) (μ : I → K)
    (hμ : ∀ i, R (g i) = μ i • (1 : Module.End K (κ → K))) :
    representation a R (PermutationWreathProduct.baseEmbedding g) =
      (∏ i, μ i) • (1 : Module.End K (⨂[K] _i : I, (κ → K))) := by
  rw [representation_base]
  apply PiTensorProduct.ext
  ext v
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
    LinearMap.smul_apply, Module.End.one_apply]
  simp_rw [hμ, LinearMap.smul_apply, Module.End.one_apply]
  exact (PiTensorProduct.tprod K).map_smul_univ μ v

/-- A scalar action is unchanged by the actual finite coordinate equivalence. -/
theorem finRepresentation_base_scalar (g : I → G) (μ : I → K)
    (hμ : ∀ i, R (g i) = μ i • (1 : Module.End K (κ → K)))
    (v : Fin (Fintype.card (I → κ)) → K) :
    finRepresentation a R (PermutationWreathProduct.baseEmbedding g) v = (∏ i, μ i) • v := by
  let E := finRepresentationEquiv a R
  obtain ⟨w, rfl⟩ := E.toLinearEquiv.surjective v
  have h := LinearMap.congr_fun (E.isIntertwining'
    (PermutationWreathProduct.baseEmbedding g)) w
  change E.toLinearEquiv (representation a R (PermutationWreathProduct.baseEmbedding g) w) =
    finRepresentation a R (PermutationWreathProduct.baseEmbedding g) (E.toLinearEquiv w) at h
  rw [representation_base_scalar a R g μ hμ] at h
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, Module.End.one_apply,
    map_smul] using h.symm

/-- The concrete tensor return is retained by the `Fin` coordinate change. -/
theorem finRepresentation_return (σ : K ≃+* K) (b : G →* Kˣ)
    (T : (Matrix κ κ K)ˣ)
    (hT : ∀ g, (T : Matrix κ κ K) * (LinearMap.toMatrix' (R g)).map σ =
      (b g : K) • LinearMap.toMatrix' (R g) * (T : Matrix κ κ K))
    (x : PermutationWreathProduct G a) :
    (CoordinateReturns.finUnit (tensorReturnMatrix (I := I) T) :
        Matrix (Fin (Fintype.card (I → κ))) (Fin (Fintype.card (I → κ))) K) *
        (LinearMap.toMatrix' (finRepresentation a R x)).map σ =
      (scalarCharacter a b x : K) • LinearMap.toMatrix' (finRepresentation a R x) *
        (CoordinateReturns.finUnit (tensorReturnMatrix (I := I) T) :
          Matrix (Fin (Fintype.card (I → κ))) (Fin (Fintype.card (I → κ))) K) :=
  CoordinateReturns.finRepresentation_return (coordinateRepresentation a R) σ
    (scalarCharacter a b) (tensorReturnMatrix T) (tensorReturnMatrix_return a R σ b T hT) x

end Feit.WreathTensor
