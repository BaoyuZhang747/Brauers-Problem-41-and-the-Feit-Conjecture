import Feit.ConjugateWeightSpecialPointsR7
import Feit.TowerAlgHomRepresentabilityR7

/-! Scalar extension of the actual determinant-one coordinate algebra is the
actual special weight-centralizer coordinate algebra. The natural matrix
diagram is conjugation by the SAME original h over every test algebra. -/

noncomputable section
open scoped TensorProduct
namespace Feit.ConjugateWeightSpecialBaseChangeR7
open Matrix ConjugateWeightRationalAlgebraR7 ConjugateWeightBaseChangeR7
open ConjugateWeightSpecialPointsR7
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3

universe u v
variable (F L I : Type u) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (h : GeneralLinearGroup I L)
  (e : Equiv.Perm I) (he : ∀i j,w (e i)=w (e j) ↔w i=w j)
  (hh : coefficients (qFrobeniusEquiv F L) h=h*permutationUnit L e)
  (hDescent : AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L I)

def equiv : BaseRing F L I w h ≃ₐ[L]
    SpecialLinearCentralizerCoordinateR6.SpecialRing L I w :=
  TowerAlgHomRepresentabilityR7.equiv F L (BaseRing F L I w h)
    (SpecialLinearCentralizerCoordinateR6.SpecialRing L I w)
    (fun A _ _ _ _ => homEquiv F L I w h e he hh hDescent A)
    (fun A C _ _ _ _ _ _ _ _ f g => homEquiv_naturality F L I w h e he hh hDescent A C f g)

theorem homEquiv_equiv :
    homEquiv F L I w h e he hh hDescent
      (SpecialLinearCentralizerCoordinateR6.SpecialRing L I w)
      (equiv F L I w h e he hh hDescent).toAlgHom=
        AlgHom.id L (SpecialLinearCentralizerCoordinateR6.SpecialRing L I w) := by
  change (homEquiv F L I w h e he hh hDescent _)
    ((homEquiv F L I w h e he hh hDescent _).symm _)=_
  exact Equiv.apply_symm_apply _ _

variable (A : Type v) [CommRing A] [Algebra F A] [Algebra L A] [IsScalarTower F L A]

theorem homEquiv_precompose (f : SpecialLinearCentralizerCoordinateR6.SpecialRing L I w →ₐ[L] A) :
    homEquiv F L I w h e he hh hDescent A
      (f.comp (equiv F L I w h e he hh hDescent).toAlgHom)=f := by
  calc
    _=f.comp (homEquiv F L I w h e he hh hDescent
      (SpecialLinearCentralizerCoordinateR6.SpecialRing L I w)
      (equiv F L I w h e he hh hDescent).toAlgHom) :=
        homEquiv_naturality F L I w h e he hh hDescent
          (SpecialLinearCentralizerCoordinateR6.SpecialRing L I w) A
          (equiv F L I w h e he hh hDescent).toAlgHom f
    _=f := by rw [homEquiv_equiv]; rfl

theorem matrix_diagram (f : SpecialLinearCentralizerCoordinateR6.SpecialRing L I w →ₐ[L] A) :
    SpecialLinearGroup.toGL (MatrixSubalgebraSpecialCoordinateR7.toSpecial F I
      (rationalAlgebra L I w h F)
      (restrict F L I w h A (f.comp (equiv F L I w h e he hh hDescent).toAlgHom))).val=
      (baseMatrix I A L h)*SpecialLinearGroup.toGL
        (SpecialLinearCentralizerCoordinateR6.toSpecial L I w f).val*(baseMatrix I A L h)⁻¹ := by
  have hm := homEquiv_matrix F L I w h e he hh hDescent A
    (f.comp (equiv F L I w h e he hh hDescent).toAlgHom)
  rw [homEquiv_precompose] at hm
  calc
    _=(baseMatrix I A L h)*((baseMatrix I A L h)⁻¹*SpecialLinearGroup.toGL
      (MatrixSubalgebraSpecialCoordinateR7.toSpecial F I (rationalAlgebra L I w h F)
        (restrict F L I w h A (f.comp (equiv F L I w h e he hh hDescent).toAlgHom))).val*
      (baseMatrix I A L h))*(baseMatrix I A L h)⁻¹ := by simp [mul_assoc]
    _=_ := by rw [←hm]

theorem matrix_entry (f : SpecialLinearCentralizerCoordinateR6.SpecialRing L I w →ₐ[L] A)
    (i j : I) :
    (MatrixSubalgebraSpecialCoordinateR7.toSpecial F I (rationalAlgebra L I w h F)
      (restrict F L I w h A (f.comp (equiv F L I w h e he hh hDescent).toAlgHom))).val.val i j=
      ((baseMatrix I A L h).val*(SpecialLinearCentralizerCoordinateR6.toSpecial L I w f).val.val*
        (baseMatrix I A L h).inv) i j := by
  exact congrArg (fun g : GeneralLinearGroup I A => g.val i j)
    (matrix_diagram F L I w h e he hh hDescent A f)

end Feit.ConjugateWeightSpecialBaseChangeR7
