import Feit.QuadraticTensorCoordinatesR7
import Mathlib.Algebra.MvPolynomial.Eval

/-! Polynomial coordinates for actual matrices over K tensor_F A, natural in
every commutative F-algebra A. This is the finite-free scalar presentation
used for the genuine unitary Gram-equation quotient. -/

noncomputable section
open scoped TensorProduct BigOperators
namespace Feit.QuadraticMatrixCoordinateR7
open QuadraticTensorCoordinatesR7

variable (I F K : Type*) [Fintype I] [DecidableEq I]
  [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)

abbrev PolynomialRing := MvPolynomial ((I × I) × Fin 2) F

def genericMatrix : Matrix I I (K ⊗[F] PolynomialRing I F) :=
  fun i j => ∑c : Fin 2, basis F K hquad c ⊗ₜ[F] MvPolynomial.X ((i,j),c)

theorem coordinate_generic (i j : I) (c : Fin 2) :
    coordinate F K hquad (PolynomialRing I F) (genericMatrix I F K hquad i j) c =
      MvPolynomial.X ((i,j),c) := by
  simp only [genericMatrix,Fin.sum_univ_two,coordinate_add,coordinate_basis]
  fin_cases c <;> simp

variable {A : Type*} [CommRing A] [Algebra F A]

def tensorMap (f : PolynomialRing I F →ₐ[F] A) :
    K ⊗[F] PolynomialRing I F →ₐ[F] K ⊗[F] A :=
  Algebra.TensorProduct.map (AlgHom.id F K) f

def toMatrix (f : PolynomialRing I F →ₐ[F] A) : Matrix I I (K ⊗[F] A) :=
  (genericMatrix I F K hquad).map (tensorMap I F K f)

def fromMatrix (M : Matrix I I (K ⊗[F] A)) : PolynomialRing I F →ₐ[F] A :=
  MvPolynomial.aeval (fun ijc => coordinate F K hquad A (M ijc.1.1 ijc.1.2) ijc.2)

theorem fromMatrix_X (M : Matrix I I (K ⊗[F] A)) (i j : I) (c : Fin 2) :
    fromMatrix I F K hquad M (MvPolynomial.X ((i,j),c)) =
      coordinate F K hquad A (M i j) c := MvPolynomial.aeval_X _ _

theorem toMatrix_coordinate (f : PolynomialRing I F →ₐ[F] A) (i j : I) (c : Fin 2) :
    coordinate F K hquad A (toMatrix I F K hquad f i j) c =
      f (MvPolynomial.X ((i,j),c)) := by
  change coordinate F K hquad A (Algebra.TensorProduct.map (AlgHom.id F K) f
    (genericMatrix I F K hquad i j)) c = _
  rw [coordinate_map,coordinate_generic]

theorem toMatrix_fromMatrix (M : Matrix I I (K ⊗[F] A)) :
    toMatrix I F K hquad (fromMatrix I F K hquad M) = M := by
  ext i j
  apply coordinate_injective F K hquad A
  intro c
  rw [toMatrix_coordinate,fromMatrix_X]

theorem fromMatrix_toMatrix (f : PolynomialRing I F →ₐ[F] A) :
    fromMatrix I F K hquad (toMatrix I F K hquad f) = f := by
  apply MvPolynomial.algHom_ext
  rintro ⟨⟨i,j⟩,c⟩
  rw [fromMatrix_X,toMatrix_coordinate]

/-- Polynomial maps are exactly the actual quadratic-tensor matrices. -/
def coordinateEquiv : (PolynomialRing I F →ₐ[F] A) ≃ Matrix I I (K ⊗[F] A) where
  toFun := toMatrix I F K hquad
  invFun := fromMatrix I F K hquad
  left_inv := fromMatrix_toMatrix I F K hquad
  right_inv := toMatrix_fromMatrix I F K hquad

variable {B : Type*} [CommRing B] [Algebra F B]

theorem toMatrix_comp (f : PolynomialRing I F →ₐ[F] A) (g : A →ₐ[F] B) :
    toMatrix I F K hquad (g.comp f) =
      (toMatrix I F K hquad f).map (Algebra.TensorProduct.map (AlgHom.id F K) g) := by
  ext i j
  exact congrArg (fun q : K ⊗[F] PolynomialRing I F →ₐ[F] K ⊗[F] B =>
      q (genericMatrix I F K hquad i j))
    (Algebra.TensorProduct.map_comp (AlgHom.id F K) (AlgHom.id F K) g f)

theorem fromMatrix_map (g : A →ₐ[F] B) (M : Matrix I I (K ⊗[F] A)) :
    fromMatrix I F K hquad (M.map (Algebra.TensorProduct.map (AlgHom.id F K) g)) =
      g.comp (fromMatrix I F K hquad M) := by
  apply (coordinateEquiv I F K hquad).injective
  change toMatrix I F K hquad _ = toMatrix I F K hquad _
  rw [toMatrix_fromMatrix,toMatrix_comp,toMatrix_fromMatrix]

end Feit.QuadraticMatrixCoordinateR7
