import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Localization.Away.Basic

/-! The genuine coordinate algebra of invertible matrices, with its natural
universal property over every commutative base algebra. No scheme-level GL,
projective quotient, centralizer, or Levi identification is asserted here. -/

noncomputable section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearCoordinateAlgebraR6

universe u v w
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]

abbrev PolynomialRing := MvPolynomial (I × I) K

def genericMatrix : Matrix I I (PolynomialRing K I) :=
  fun i j => MvPolynomial.X (i,j)

abbrev CoordinateRing := Localization.Away (Matrix.det (genericMatrix K I))

def entry (i j : I) : CoordinateRing K I :=
  algebraMap (PolynomialRing K I) (CoordinateRing K I) (MvPolynomial.X (i,j))

def universalMatrix : Matrix I I (CoordinateRing K I) :=
  fun i j => entry K I i j

theorem universalMatrix_det : Matrix.det (universalMatrix K I) =
    algebraMap (PolynomialRing K I) (CoordinateRing K I) (Matrix.det (genericMatrix K I)) := by
  exact ((algebraMap (PolynomialRing K I) (CoordinateRing K I)).map_det
    (genericMatrix K I)).symm

def universal : Matrix.GeneralLinearGroup I (CoordinateRing K I) :=
  Matrix.GeneralLinearGroup.mk'' (universalMatrix K I) (by
    rw [universalMatrix_det]
    exact IsLocalization.Away.algebraMap_isUnit (Matrix.det (genericMatrix K I)))

theorem universal_apply (i j : I) : universal K I i j = entry K I i j := by
  simp [universal,universalMatrix]

variable {A : Type v} [CommRing A] [Algebra K A]

def toMatrix (f : CoordinateRing K I →ₐ[K] A) : Matrix.GeneralLinearGroup I A :=
  Matrix.GeneralLinearGroup.map f.toRingHom (universal K I)

theorem toMatrix_apply (f : CoordinateRing K I →ₐ[K] A) (i j : I) :
    toMatrix K I f i j = f (entry K I i j) := by
  change f (universal K I i j) = _
  rw [universal_apply]

def matrixEval (g : Matrix.GeneralLinearGroup I A) : PolynomialRing K I →ₐ[K] A :=
  MvPolynomial.aeval (fun ij => g ij.1 ij.2)

theorem matrixEval_det (g : Matrix.GeneralLinearGroup I A) :
    matrixEval K I g (Matrix.det (genericMatrix K I)) = Matrix.det g.val := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  exact MvPolynomial.aeval_X _ _

def fromMatrix (g : Matrix.GeneralLinearGroup I A) : CoordinateRing K I →ₐ[K] A :=
  IsLocalization.Away.liftAlgHom (f := matrixEval K I g)
    (Matrix.det (genericMatrix K I)) (by
      rw [matrixEval_det]
      exact (Matrix.GeneralLinearGroup.det g).isUnit)

theorem fromMatrix_entry (g : Matrix.GeneralLinearGroup I A) (i j : I) :
    fromMatrix K I g (entry K I i j) = g i j := by
  simp [fromMatrix,entry,matrixEval,IsLocalization.Away.liftAlgHom_apply]

theorem toMatrix_fromMatrix (g : Matrix.GeneralLinearGroup I A) :
    toMatrix K I (fromMatrix K I g) = g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [toMatrix_apply,fromMatrix_entry]

theorem fromMatrix_toMatrix (f : CoordinateRing K I →ₐ[K] A) :
    fromMatrix K I (toMatrix K I f) = f := by
  apply IsLocalization.algHom_ext (Submonoid.powers (Matrix.det (genericMatrix K I)))
  apply MvPolynomial.algHom_ext
  intro ij
  change fromMatrix K I (toMatrix K I f) (entry K I ij.1 ij.2) =
    f (entry K I ij.1 ij.2)
  rw [fromMatrix_entry,toMatrix_apply]

/-- Actual algebra maps out of the determinant localization are exactly
invertible matrices, including the zero-dimensional case. -/
def coordinateEquiv : (CoordinateRing K I →ₐ[K] A) ≃ Matrix.GeneralLinearGroup I A where
  toFun := toMatrix K I
  invFun := fromMatrix K I
  left_inv := fromMatrix_toMatrix K I
  right_inv := toMatrix_fromMatrix K I

variable {B : Type w} [CommRing B] [Algebra K B]

theorem toMatrix_comp (f : CoordinateRing K I →ₐ[K] A) (g : A →ₐ[K] B) :
    toMatrix K I (g.comp f) = Matrix.GeneralLinearGroup.map g.toRingHom (toMatrix K I f) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change (g.comp f) (universal K I i j) = g (f (universal K I i j))
  rfl

theorem fromMatrix_map (g : A →ₐ[K] B) (x : Matrix.GeneralLinearGroup I A) :
    fromMatrix K I (Matrix.GeneralLinearGroup.map g.toRingHom x) =
      g.comp (fromMatrix K I x) := by
  apply (coordinateEquiv K I).injective
  change toMatrix K I _ = toMatrix K I _
  rw [toMatrix_fromMatrix,toMatrix_comp,toMatrix_fromMatrix]

end Feit.GeneralLinearCoordinateAlgebraR6
