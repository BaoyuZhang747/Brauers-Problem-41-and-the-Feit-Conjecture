import Feit.NoncommutativeScalarTowerR7

/-! The literal matrix diagram for iterated scalar extension of a concrete
matrix subalgebra. It holds over every commutative larger-field algebra,
with the same coefficient embeddings and their full naturality square. -/

noncomputable section
open scoped TensorProduct
namespace Feit.MatrixSubalgebraTowerR7
open MatrixSubalgebraBaseChangeR7

variable (F L A I : Type*) [Field F] [Field L] [CommRing A]
  [Algebra F L] [Algebra F A] [Algebra L A] [IsScalarTower F L A]
  [Fintype I] [DecidableEq I] (B : Subalgebra F (Matrix I I F))

def iteratedMatrixMap : A ⊗[L] (L ⊗[F] B) →ₐ[A] Matrix I I A :=
  (AlgHom.liftEquiv L A (L ⊗[F] B) (Matrix I I A))
    ((Algebra.ofId L A).mapMatrix.comp (baseChange F L I B))

theorem iteratedMatrixMap_tmul (a : A) (y : L ⊗[F] B) :
    iteratedMatrixMap F L A I B (a ⊗ₜ[L] y)=
      a • (baseChange F L I B y).map (algebraMap L A) := rfl

theorem matrix_diagram (x : A ⊗[L] (L ⊗[F] B)) :
    iteratedMatrixMap F L A I B x=
      baseChange F A I B (NoncommutativeScalarTowerR7.cancel F L A B x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a y =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero]
    | add y z hy hz => simp only [TensorProduct.tmul_add,map_add,hy,hz]
    | tmul l b =>
      rw [iteratedMatrixMap_tmul,baseChange_tmul,NoncommutativeScalarTowerR7.cancel_tmul,baseChange_tmul]
      ext i j
      change a*algebraMap L A (l*algebraMap F L (b.val i j))=(l • a)*algebraMap F A (b.val i j)
      rw [map_mul,←IsScalarTower.algebraMap_apply F L A]
      simp only [Algebra.smul_def,mul_assoc,mul_comm,mul_left_comm]

theorem matrix_diagram_hom :
    iteratedMatrixMap F L A I B=(baseChange F A I B).comp
      (NoncommutativeScalarTowerR7.cancel F L A B).toAlgHom := by
  apply AlgHom.ext
  exact matrix_diagram F L A I B

theorem iteratedMatrixMap_injective : Function.Injective (iteratedMatrixMap F L A I B) := by
  rw [matrix_diagram_hom]
  exact (baseChange_injective F A I B).comp (NoncommutativeScalarTowerR7.cancel F L A B).injective

theorem range_eq_direct :
    LinearMap.range (iteratedMatrixMap F L A I B).toLinearMap=
      LinearMap.range (baseChange F A I B).toLinearMap := by
  ext M
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨NoncommutativeScalarTowerR7.cancel F L A B x,(matrix_diagram F L A I B x).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨(NoncommutativeScalarTowerR7.cancel F L A B).symm x,?_⟩
    change iteratedMatrixMap F L A I B ((NoncommutativeScalarTowerR7.cancel F L A B).symm x)=_
    rw [matrix_diagram,AlgEquiv.apply_symm_apply]
    rfl

variable (C : Type*) [CommRing C] [Algebra F C] [Algebra L C] [IsScalarTower F L C]

theorem naturality (f : A →ₐ[L] C) (x : A ⊗[L] (L ⊗[F] B)) :
    f.mapMatrix (iteratedMatrixMap F L A I B x)=
      iteratedMatrixMap F L C I B (Algebra.TensorProduct.map f (AlgHom.id L (L ⊗[F] B)) x) := by
  change (f.restrictScalars F).mapMatrix (iteratedMatrixMap F L A I B x)=_
  rw [matrix_diagram,MatrixSubalgebraBaseChangeR7.naturality,
    NoncommutativeScalarTowerR7.naturality,←matrix_diagram]

end Feit.MatrixSubalgebraTowerR7
