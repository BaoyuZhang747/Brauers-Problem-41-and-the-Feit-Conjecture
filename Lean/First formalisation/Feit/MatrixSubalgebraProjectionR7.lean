import Feit.MatrixSubalgebraUnitFunctorR7

/-! A concrete natural projection onto the scalar extension of an actual
matrix subalgebra. The retraction is constructed by linear algebra over F,
not supplied as an input. Its fixed equations work over every test algebra. -/

noncomputable section
open scoped TensorProduct
namespace Feit.MatrixSubalgebraProjectionR7
open MatrixSubalgebraBaseChangeR7 TensorProduct

variable (F I : Type*) [Field F] [Fintype I] [DecidableEq I]
  (B : Subalgebra F (Matrix I I F))

def retraction : Matrix I I F →ₗ[F] B := B.val.toLinearMap.leftInverse

theorem retraction_subtype (b : B) : retraction F I B b.val = b :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr Subtype.val_injective) b

variable (A : Type*) [CommRing A] [Algebra F A]

def tensorRetraction : A ⊗[F] Matrix I I F →ₗ[F] A ⊗[F] B :=
  TensorProduct.map (LinearMap.id : A →ₗ[F] A) (retraction F I B)

def projection (M : Matrix I I A) : Matrix I I A :=
  baseChange F A I B (tensorRetraction F I B A ((matrixEquiv F A I).symm M))

theorem projection_zero : projection F I B A 0 = 0 := by
  simp only [projection,map_zero]

theorem projection_add (M N : Matrix I I A) :
    projection F I B A (M+N)=projection F I B A M+projection F I B A N := by
  simp only [projection,map_add]

theorem projection_tmul (a : A) (M : Matrix I I F) :
    projection F I B A (a • M.map (algebraMap F A)) =
      a • (retraction F I B M).val.map (algebraMap F A) := by
  change baseChange F A I B (tensorRetraction F I B A
    ((matrixEquiv F A I).symm (matrixEquiv F A I (a ⊗ₜ[F] M)))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

theorem projection_baseChange (x : A ⊗[F] B) :
    projection F I B A (baseChange F A I B x) = baseChange F A I B x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,projection_zero]
  | tmul a b => rw [baseChange_tmul,projection_tmul,retraction_subtype]
  | add x y hx hy => rw [map_add,projection_add,hx,hy]

theorem projection_eq_iff (M : Matrix I I A) :
    projection F I B A M = M ↔
      M ∈ LinearMap.range (baseChange F A I B).toLinearMap := by
  constructor
  · intro hM
    exact ⟨tensorRetraction F I B A ((matrixEquiv F A I).symm M),hM⟩
  · rintro ⟨x,rfl⟩
    exact projection_baseChange F I B A x

theorem projection_idempotent (M : Matrix I I A) :
    projection F I B A (projection F I B A M)=projection F I B A M :=
  projection_baseChange F I B A _

variable (C : Type*) [CommRing C] [Algebra F C]

theorem naturality (f : A →ₐ[F] C) (M : Matrix I I A) :
    f.mapMatrix (projection F I B A M)=projection F I B C (f.mapMatrix M) := by
  obtain ⟨x,rfl⟩ := (matrixEquiv F A I).surjective M
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero,projection_zero]
  | tmul a N =>
    rw [matrixEquiv_tmul,projection_tmul]
    have hm (Y : Matrix I I F) :
        f.mapMatrix (a • Y.map (algebraMap F A)) =
          f a • Y.map (algebraMap F C) := by
      ext i j
      change f (a*algebraMap F A (Y i j))=f a*algebraMap F C (Y i j)
      rw [map_mul,f.commutes]
    rw [hm,hm,projection_tmul]
  | add x y hx hy => simp only [map_add,projection_add,hx,hy]

theorem mem_points_iff_projection (g : Matrix.GeneralLinearGroup I A) :
    g ∈ MatrixSubalgebraUnitFunctorR7.points F A I B ↔
      projection F I B A g.val=g.val ∧ projection F I B A g.inv=g.inv := by
  rw [MatrixSubalgebraUnitFunctorR7.mem_points_iff_range,projection_eq_iff,projection_eq_iff]

end Feit.MatrixSubalgebraProjectionR7
