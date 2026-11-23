import Feit.MatrixSubalgebraTowerR7
import Feit.MatrixSubalgebraUnitFunctorR7

/-! Iterated base change of actual matrix-algebra units and their actual
determinant-one kernels. All equivalences preserve literal matrix inclusion
and are natural in the commutative larger-field test algebra. -/

noncomputable section
open scoped TensorProduct
namespace Feit.MatrixSubalgebraTowerUnitsR7
open Matrix MatrixSubalgebraTowerR7 MatrixSubalgebraUnitFunctorR7

variable (F L A I : Type*) [Field F] [Field L] [CommRing A]
  [Algebra F L] [Algebra F A] [Algebra L A] [IsScalarTower F L A]
  [Fintype I] [DecidableEq I] (B : Subalgebra F (Matrix I I F))

def iteratedUnitMap : (A ⊗[L] (L ⊗[F] B))ˣ →* GeneralLinearGroup I A :=
  Units.map (iteratedMatrixMap F L A I B).toMonoidHom

def unitEquiv : (A ⊗[L] (L ⊗[F] B))ˣ ≃* (A ⊗[F] B)ˣ :=
  Units.mapEquiv (NoncommutativeScalarTowerR7.cancel F L A B).toMulEquiv

theorem unit_matrix_diagram (u : (A ⊗[L] (L ⊗[F] B))ˣ) :
    iteratedUnitMap F L A I B u=unitMap F A I B (unitEquiv F L A I B u) := by
  apply Units.ext
  exact matrix_diagram F L A I B u.val

theorem unit_range_eq : (iteratedUnitMap F L A I B).range=points F A I B := by
  ext g
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨unitEquiv F L A I B u,(unit_matrix_diagram F L A I B u).symm⟩
  · rintro ⟨u,rfl⟩
    refine ⟨(unitEquiv F L A I B).symm u,?_⟩
    rw [unit_matrix_diagram,MulEquiv.apply_symm_apply]

theorem determinant_diagram (u : (A ⊗[L] (L ⊗[F] B))ˣ) :
    GeneralLinearGroup.det (iteratedUnitMap F L A I B u)=
      GeneralLinearGroup.det (unitMap F A I B (unitEquiv F L A I B u)) :=
  congrArg GeneralLinearGroup.det (unit_matrix_diagram F L A I B u)

def directKernel : Subgroup (A ⊗[F] B)ˣ :=
  (GeneralLinearGroup.det.comp (unitMap F A I B)).ker

def iteratedKernel : Subgroup (A ⊗[L] (L ⊗[F] B))ˣ :=
  (GeneralLinearGroup.det.comp (iteratedUnitMap F L A I B)).ker

def kernelEquiv : iteratedKernel F L A I B ≃* directKernel F A I B where
  toFun u := ⟨unitEquiv F L A I B u.val,by
    change GeneralLinearGroup.det (unitMap F A I B (unitEquiv F L A I B u.val))=1
    rw [←determinant_diagram]
    exact u.property⟩
  invFun u := ⟨(unitEquiv F L A I B).symm u.val,by
    change GeneralLinearGroup.det (iteratedUnitMap F L A I B ((unitEquiv F L A I B).symm u.val))=1
    rw [determinant_diagram,MulEquiv.apply_symm_apply]
    exact u.property⟩
  left_inv u := Subtype.ext ((unitEquiv F L A I B).symm_apply_apply u.val)
  right_inv u := Subtype.ext ((unitEquiv F L A I B).apply_symm_apply u.val)
  map_mul' u v := Subtype.ext ((unitEquiv F L A I B).map_mul u.val v.val)

theorem kernel_matrix_diagram (u : iteratedKernel F L A I B) :
    unitMap F A I B (kernelEquiv F L A I B u).val=iteratedUnitMap F L A I B u.val :=
  (unit_matrix_diagram F L A I B u.val).symm

variable (C : Type*) [CommRing C] [Algebra F C] [Algebra L C] [IsScalarTower F L C]

def directMap (f : A →ₐ[L] C) : (A ⊗[F] B)ˣ →* (C ⊗[F] B)ˣ :=
  Units.map (Algebra.TensorProduct.map (f.restrictScalars F) (AlgHom.id F B)).toMonoidHom

def iteratedMap (f : A →ₐ[L] C) : (A ⊗[L] (L ⊗[F] B))ˣ →* (C ⊗[L] (L ⊗[F] B))ˣ :=
  Units.map (Algebra.TensorProduct.map f (AlgHom.id L (L ⊗[F] B))).toMonoidHom

theorem unitEquiv_naturality (f : A →ₐ[L] C) (u : (A ⊗[L] (L ⊗[F] B))ˣ) :
    directMap F L A I B C f (unitEquiv F L A I B u)=
      unitEquiv F L C I B (iteratedMap F L A I B C f u) := by
  apply Units.ext
  exact NoncommutativeScalarTowerR7.naturality F L A B C f u.val

theorem iteratedUnitMap_naturality (f : A →ₐ[L] C) (u : (A ⊗[L] (L ⊗[F] B))ˣ) :
    GeneralLinearGroup.map f.toRingHom (iteratedUnitMap F L A I B u)=
      iteratedUnitMap F L C I B (iteratedMap F L A I B C f u) := by
  apply Units.ext
  exact MatrixSubalgebraTowerR7.naturality F L A I B C f u.val

def directKernelMap (f : A →ₐ[L] C) : directKernel F A I B →* directKernel F C I B where
  toFun u := ⟨directMap F L A I B C f u.val,by
    change GeneralLinearGroup.det (unitMap F C I B (directMap F L A I B C f u.val))=1
    simp only [directMap]
    rw [←unitMap_naturality F A I B C (f.restrictScalars F) u.val]
    change GeneralLinearGroup.det (GeneralLinearGroup.map f.toRingHom (unitMap F A I B u.val))=1
    rw [GeneralLinearGroup.map_det]
    rw [show GeneralLinearGroup.det (unitMap F A I B u.val)=1 from u.property,map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' u v := Subtype.ext (map_mul _ u.val v.val)

def iteratedKernelMap (f : A →ₐ[L] C) : iteratedKernel F L A I B →* iteratedKernel F L C I B where
  toFun u := ⟨iteratedMap F L A I B C f u.val,by
    change GeneralLinearGroup.det (iteratedUnitMap F L C I B (iteratedMap F L A I B C f u.val))=1
    rw [←iteratedUnitMap_naturality,GeneralLinearGroup.map_det]
    rw [show GeneralLinearGroup.det (iteratedUnitMap F L A I B u.val)=1 from u.property,map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' u v := Subtype.ext (map_mul _ u.val v.val)

theorem kernelEquiv_naturality (f : A →ₐ[L] C) (u : iteratedKernel F L A I B) :
    directKernelMap F L A I B C f (kernelEquiv F L A I B u)=
      kernelEquiv F L C I B (iteratedKernelMap F L A I B C f u) := by
  apply Subtype.ext
  exact unitEquiv_naturality F L A I B C f u.val

end Feit.MatrixSubalgebraTowerUnitsR7
