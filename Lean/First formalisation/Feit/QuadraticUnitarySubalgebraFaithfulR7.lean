import Feit.QuadraticUnitarySubalgebraPointsR7

/-! Actual lower-unitary membership is reflected by injective scalar maps.
The field extension A -> L tensor A is proved injective, including when A
is nonreduced or zero. Thus no faithful-flatness or descent premise is
added to the later original-source action theorem. -/

noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.QuadraticUnitarySubalgebraFaithfulR7
open Matrix

theorem projection_eq_iff_map (K I : Type*) [Field K] [Fintype I] [DecidableEq I]
    (E : Subalgebra K (Matrix I I K)) (A B : Type*) [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A→ₐ[K]B) (hf : Function.Injective f)
    (M : Matrix I I A) :
    MatrixSubalgebraProjectionR7.projection K I E A M=M ↔
      MatrixSubalgebraProjectionR7.projection K I E B (f.mapMatrix M)=f.mapMatrix M := by
  constructor
  · intro hM
    rw [←MatrixSubalgebraProjectionR7.naturality,hM]
  · intro hM
    ext i j
    apply hf
    exact congrArg (fun N : Matrix I I B=>N i j)
      ((MatrixSubalgebraProjectionR7.naturality K I E A B f M).trans hM)

variable (F K : Type*) [Field F] [Field K] [Algebra F K]
  (A B : Type*) [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
  (f : A→ₐ[F]B) (hf : Function.Injective f)

include hf in
theorem tensorMap_injective :
    Function.Injective (QuadraticUnitarySubalgebraPointsR7.tensorMap F K A B f) := by
  exact TensorProduct.map_injective_of_flat_flat (LinearMap.id : K→ₗ[F]K)
    f.toLinearMap Function.injective_id hf

variable (I : Type*) [Fintype I] [DecidableEq I] [Finite F]
  (hquad : Module.finrank F K=2) (E : Subalgebra K (Matrix I I K))

include hf in
theorem map_mem_iff (g : QuadraticSplitUnitaryCoordinatesR7.unitary I F K hquad A) :
    QuadraticSplitUnitaryCoordinatesR7.map I F K hquad F A B f g∈
      QuadraticUnitarySubalgebraPointsR7.points I F K hquad E B ↔
    g∈QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A := by
  rw [QuadraticUnitarySubalgebraPointsR7.mem_points_iff_projection,
    QuadraticUnitarySubalgebraPointsR7.mem_points_iff_projection]
  exact and_congr
    (projection_eq_iff_map K I E (K⊗[F]A) (K⊗[F]B)
      (QuadraticUnitarySubalgebraPointsR7.tensorMap F K A B f)
        (tensorMap_injective F K A B f hf) g.val.val).symm
    (projection_eq_iff_map K I E (K⊗[F]A) (K⊗[F]B)
      (QuadraticUnitarySubalgebraPointsR7.tensorMap F K A B f)
        (tensorMap_injective F K A B f hf) g.val.inv).symm

theorem includeRight_injective (F L A : Type*) [Field F] [Field L] [Algebra F L]
    [CommRing A] [Algebra F A] :
    Function.Injective (Algebra.TensorProduct.includeRight : A→ₐ[F]L⊗[F]A) := by
  have hi := TensorProduct.map_injective_of_flat_flat (Algebra.linearMap F L)
    (LinearMap.id : A→ₗ[F]A) (algebraMap F L).injective Function.injective_id
  intro a b hab
  apply (TensorProduct.lid F A).symm.injective
  apply hi
  change (algebraMap F L) 1 ⊗ₜ[F] a=(algebraMap F L) 1 ⊗ₜ[F] b
  simpa only [map_one,Algebra.TensorProduct.includeRight_apply] using hab

theorem extension_mem_iff (L : Type*) [Field L] [Algebra F L]
    (g : QuadraticSplitUnitaryCoordinatesR7.unitary I F K hquad A) :
    QuadraticSplitUnitaryCoordinatesR7.map I F K hquad F A (L⊗[F]A)
      Algebra.TensorProduct.includeRight g∈QuadraticUnitarySubalgebraPointsR7.points I F K hquad E (L⊗[F]A) ↔
    g∈QuadraticUnitarySubalgebraPointsR7.points I F K hquad E A :=
  map_mem_iff F K A (L⊗[F]A) Algebra.TensorProduct.includeRight
    (includeRight_injective F L A) I hquad E g

end Feit.QuadraticUnitarySubalgebraFaithfulR7
