import Feit.WreathTensor
import Feit.TensorCentralInvariance

/-!
# The actual wreath tensor action kills the product scalar kernel

The scalar formula is proved on pure tensors using multilinearity, and hence
holds on the complete tensor space. Applying it to both actual representations
with the same coefficient scalar gives both kernel containments needed before
the quotient step in `red:components`. No tensor scalar formula or kernel
containment is assumed for the resulting wreath representations.
-/

noncomputable section

namespace Feit

open scoped TensorProduct

variable {I D H A E : Type*} [Fintype I] [Group D] [Group H] [Group A]
    [AddCommGroup E] [Module ℂ E]

/-- The computed scalar action of actual coefficient tuples in the wreath
tensor representation is the product of their individual scalars. -/
theorem wreathTensor_coordinate_scalar
    (p : A →* Equiv.Perm I) (j : D →* H) (ω : D →* ℂˣ)
    (R : Representation ℂ H E)
    (hscalar : ∀ d : D, R (j d) = (ω d : ℂ) • (1 : Module.End ℂ E))
    (d : I → D) :
    WreathTensor.representation p R (wreathCoordinateHom p j d) =
      (coordinateScalarHom ω d : ℂ) • (1 : Module.End ℂ (⨂[ℂ] _i : I, E)) := by
  apply PiTensorProduct.ext
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, Module.End.one_apply]
  rw [WreathTensor.representation_tprod]
  simp only [wreathCoordinateHom, MonoidHom.comp_apply,
    PermutationWreathProduct.baseEmbedding_right, map_one, Equiv.Perm.one_def,
    Equiv.refl_symm, Equiv.refl_apply, PermutationWreathProduct.baseEmbedding_left]
  have hperm : (p (1 : A)).symm = Equiv.refl I := by rw [map_one]; rfl
  rw [hperm]
  change PiTensorProduct.tprod ℂ (fun i => R (j (d i)) (v i)) = _
  simp_rw [hscalar, LinearMap.smul_apply, Module.End.one_apply]
  rw [(PiTensorProduct.tprod ℂ).map_smul_univ]
  congr 1
  simp [coordinateScalarHom]

/-- The actual wreath tensor representation kills the embedded product
scalar kernel, deduced from its factor representation's scalar action. -/
theorem wreathTensor_scalar_kernel_le
    (p : A →* Equiv.Perm I) (j : D →* H) (ω : D →* ℂˣ)
    (R : Representation ℂ H E)
    (hscalar : ∀ d : D, R (j d) = (ω d : ℂ) • (1 : Module.End ℂ E)) :
    wreathScalarKernel p j ω ≤ (WreathTensor.representation p R).ker :=
  wreathScalarKernel_le_representation_kernel p j ω (WreathTensor.representation p R)
    (wreathTensor_coordinate_scalar p j ω R hscalar)

/-- Both actual wreath tensor actions kill their images of the same scalar
kernel, even when the two representations have different ambient groups and
different dimensions. This is the shared-kernel step for the matched pair. -/
theorem wreathTensor_common_scalar_kernels
    {L F : Type*} [Group L] [AddCommGroup F] [Module ℂ F]
    (p : A →* Equiv.Perm I) (j : D →* H) (k : D →* L) (ω : D →* ℂˣ)
    (R : Representation ℂ H E) (S : Representation ℂ L F)
    (hR : ∀ d : D, R (j d) = (ω d : ℂ) • (1 : Module.End ℂ E))
    (hS : ∀ d : D, S (k d) = (ω d : ℂ) • (1 : Module.End ℂ F)) :
    wreathScalarKernel p j ω ≤ (WreathTensor.representation p R).ker ∧
      wreathScalarKernel p k ω ≤ (WreathTensor.representation p S).ker :=
  ⟨wreathTensor_scalar_kernel_le p j ω R hR, wreathTensor_scalar_kernel_le p k ω S hS⟩

/-- In particular an irreducible's central scalar kernel is killed by its
actual wreath tensor representation, without any additional scalar premise. -/
theorem ordinary_wreath_central_kernel_le
    (p : A →* Equiv.Perm I) (χ : OrdinaryIrreducibleCharacter H) :
    wreathScalarKernel p (Subgroup.center H).subtype χ.centralCharacter ≤
      (WreathTensor.representation p χ.representation).ker :=
  wreathTensor_scalar_kernel_le p _ _ _ χ.representation_center

/-- The same conclusion holds for an actual extension of an irreducible
representation from a subgroup, on its retained coordinate space. -/
theorem wreath_extension_central_kernel_le
    (p : A →* Equiv.Perm I) (T : Subgroup H)
    (χ : OrdinaryIrreducibleCharacter T)
    (R : Representation ℂ H (Fin χ.dimension → ℂ))
    (hR : R.comp T.subtype = χ.representation) :
    wreathScalarKernel p (T.subtype.comp (Subgroup.center T).subtype) χ.centralCharacter ≤
      (WreathTensor.representation p R).ker := by
  apply wreathTensor_scalar_kernel_le
  intro z
  have hz := congrArg (fun P : Representation ℂ T (Fin χ.dimension → ℂ) => P z) hR
  exact hz.trans (χ.representation_center z)

end Feit
