import Feit.RationalMatrixBaseChangeR2
import Feit.ImportedRingTheoryFlatDomainR6

/-! Canonical scalar extension of a concrete matrix subalgebra.
The map is injective by flat base change of the literal inclusion, and its
range is exactly the larger-field span of the original embedded matrices.
No descent, spanning, injectivity or algebra-decomposition premise is used. -/

noncomputable section
open scoped TensorProduct
namespace Feit.MatrixSubalgebraScalarExtensionR7
open TensorProduct

variable (F L I : Type*) [Field F] [Field L] [Algebra F L]
  [Fintype I] [DecidableEq I]

/-- The actual ambient matrix scalar-extension equivalence. -/
def matrixEquiv : L ⊗[F] Matrix I I F ≃ₐ[L] Matrix I I L :=
  { (matrixEquivTensor I F L).symm.toRingEquiv with
    commutes' := by
      intro a
      change (matrixEquivTensor I F L).symm (a ⊗ₜ[F] (1 : Matrix I I F)) = _
      rw [matrixEquivTensor_apply_symm]
      simp [Algebra.algebraMap_eq_smul_one] }

@[simp] theorem matrixEquiv_tmul (a : L) (M : Matrix I I F) :
    matrixEquiv F L I (a ⊗ₜ[F] M)=a • M.map (algebraMap F L) := rfl

variable (B : Subalgebra F (Matrix I I F))

/-- Scalar extension of the original inclusion, followed by matrix base change. -/
def baseChange : L ⊗[F] B →ₐ[L] Matrix I I L :=
  (matrixEquiv F L I).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id L L) B.val)

@[simp] theorem baseChange_tmul (a : L) (b : B) :
    baseChange F L I B (a ⊗ₜ[F] b)=a • b.val.map (algebraMap F L) := rfl

theorem tensorSubtype_injective :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id L L) B.val) := by
  have hi := TensorProduct.map_injective_of_flat_flat
    (LinearMap.id : L →ₗ[F] L) B.val.toLinearMap Function.injective_id Subtype.val_injective
  exact hi

theorem baseChange_injective : Function.Injective (baseChange F L I B) :=
  (matrixEquiv F L I).injective.comp (tensorSubtype_injective F L I B)

/-- The linear range is the literal span of the coefficient-embedded subalgebra. -/
theorem range_eq_span :
    LinearMap.range (baseChange F L I B).toLinearMap =
      Submodule.span L (Set.range (fun b : B => b.val.map (algebraMap F L))) := by
  apply le_antisymm
  · rintro M ⟨x,rfl⟩
    induction x using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero]
      exact Submodule.zero_mem _
    | tmul a b =>
      change baseChange F L I B (a ⊗ₜ[F] b) ∈ _
      rw [baseChange_tmul]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨b,rfl⟩)
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  · apply Submodule.span_le.mpr
    rintro M ⟨b,rfl⟩
    exact ⟨1 ⊗ₜ[F] b,by simp only [AlgHom.toLinearMap_apply,baseChange_tmul,one_smul]⟩

theorem mem_range_iff (M : Matrix I I L) :
    M∈LinearMap.range (baseChange F L I B).toLinearMap ↔
      M∈Submodule.span L (Set.range (fun b : B => b.val.map (algebraMap F L))) := by
  rw [range_eq_span]

end Feit.MatrixSubalgebraScalarExtensionR7
