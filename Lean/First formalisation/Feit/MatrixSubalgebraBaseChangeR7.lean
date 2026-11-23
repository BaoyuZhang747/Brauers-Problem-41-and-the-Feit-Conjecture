import Feit.MatrixSubalgebraScalarExtensionR7

/-! Scalar extension of concrete matrix subalgebras over every commutative
test algebra, including nonreduced and zero algebras. The canonical map is
injective and has the literal scalar-span range. All maps are natural in
the test algebra; the earlier field specialization is retained exactly. -/

noncomputable section
open scoped TensorProduct
namespace Feit.MatrixSubalgebraBaseChangeR7
open TensorProduct

variable (F A I : Type*) [Field F] [CommRing A] [Algebra F A]
  [Fintype I] [DecidableEq I]

/-- The actual ambient matrix scalar-extension equivalence. -/
def matrixEquiv : A ⊗[F] Matrix I I F ≃ₐ[A] Matrix I I A :=
  { (matrixEquivTensor I F A).symm.toRingEquiv with
    commutes' := by
      intro a
      change (matrixEquivTensor I F A).symm (a ⊗ₜ[F] (1 : Matrix I I F)) = _
      rw [matrixEquivTensor_apply_symm]
      simp [Algebra.algebraMap_eq_smul_one] }

@[simp] theorem matrixEquiv_tmul (a : A) (M : Matrix I I F) :
    matrixEquiv F A I (a ⊗ₜ[F] M)=a • M.map (algebraMap F A) := rfl

variable (B : Subalgebra F (Matrix I I F))

/-- Scalar extension of the original inclusion, followed by matrix base change. -/
def baseChange : A ⊗[F] B →ₐ[A] Matrix I I A :=
  (matrixEquiv F A I).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id A A) B.val)

@[simp] theorem baseChange_tmul (a : A) (b : B) :
    baseChange F A I B (a ⊗ₜ[F] b)=a • b.val.map (algebraMap F A) := rfl

theorem tensorSubtype_injective :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id A A) B.val) := by
  have hi := TensorProduct.map_injective_of_flat_flat
    (LinearMap.id : A →ₗ[F] A) B.val.toLinearMap Function.injective_id Subtype.val_injective
  exact hi

theorem baseChange_injective : Function.Injective (baseChange F A I B) :=
  (matrixEquiv F A I).injective.comp (tensorSubtype_injective F A I B)

/-- The linear range is the literal span of the coefficient-embedded subalgebra. -/
theorem range_eq_span :
    LinearMap.range (baseChange F A I B).toLinearMap =
      Submodule.span A (Set.range (fun b : B => b.val.map (algebraMap F A))) := by
  apply le_antisymm
  · rintro M ⟨x,rfl⟩
    induction x using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero]
      exact Submodule.zero_mem _
    | tmul a b =>
      change baseChange F A I B (a ⊗ₜ[F] b) ∈ _
      rw [baseChange_tmul]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨b,rfl⟩)
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  · apply Submodule.span_le.mpr
    rintro M ⟨b,rfl⟩
    exact ⟨1 ⊗ₜ[F] b,by simp only [AlgHom.toLinearMap_apply,baseChange_tmul,one_smul]⟩

theorem mem_range_iff (M : Matrix I I A) :
    M∈LinearMap.range (baseChange F A I B).toLinearMap ↔
      M∈Submodule.span A (Set.range (fun b : B => b.val.map (algebraMap F A))) := by
  rw [range_eq_span]


variable (C : Type*) [CommRing C] [Algebra F C]

theorem naturality (f : A →ₐ[F] C) (x : A ⊗[F] B) :
    f.mapMatrix (baseChange F A I B x)=
      baseChange F C I B (Algebra.TensorProduct.map f (AlgHom.id F B) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    rw [baseChange_tmul,Algebra.TensorProduct.map_tmul,baseChange_tmul]
    ext i j
    change f (a*algebraMap F A (b.val i j))=f a*algebraMap F C (b.val i j)
    rw [map_mul,f.commutes]
  | add x y hx hy =>
    simp only [map_add,hx,hy]

theorem naturality_hom (f : A →ₐ[F] C) :
    f.mapMatrix.comp ((baseChange F A I B).restrictScalars F)=
      ((baseChange F C I B).restrictScalars F).comp
        (Algebra.TensorProduct.map f (AlgHom.id F B)) := by
  apply AlgHom.ext
  intro x
  exact naturality F A I B C f x

theorem range_map_mem (f : A →ₐ[F] C) (M : Matrix I I A)
    (hM : M∈LinearMap.range (baseChange F A I B).toLinearMap) :
    f.mapMatrix M∈LinearMap.range (baseChange F C I B).toLinearMap := by
  obtain ⟨x,rfl⟩ := hM
  exact ⟨Algebra.TensorProduct.map f (AlgHom.id F B) x,(naturality F A I B C f x).symm⟩

theorem field_specialization (L : Type*) [Field L] [Algebra F L] :
    baseChange F L I B=MatrixSubalgebraScalarExtensionR7.baseChange F L I B := rfl

end Feit.MatrixSubalgebraBaseChangeR7
