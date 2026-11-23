import Feit.ConjugateWeightCoordinatePointsR7
import Feit.TowerAlgHomRepresentabilityR7

/-! The actual coordinate-ring isomorphism for base change of the represented
rational unit group. Its matrix diagram is conjugation by the SAME h over
every test algebra, not merely an abstract isomorphism of point groups. -/

noncomputable section
open scoped TensorProduct
namespace Feit.ConjugateWeightCoordinateBaseChangeR7
open Matrix ConjugateWeightRationalAlgebraR7 ConjugateWeightBaseChangeR7
open ConjugateWeightCoordinatePointsR7
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3

universe u v
variable (F L I : Type u) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (h : GeneralLinearGroup I L)
  (e : Equiv.Perm I) (he : ∀i j,w (e i)=w (e j) ↔w i=w j)
  (hh : coefficients (qFrobeniusEquiv F L) h=h*permutationUnit L e)
  (hDescent : AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L I)

def equiv : BaseRing F L I w h ≃ₐ[L]
    GeneralLinearCentralizerCoordinateR6.CentralizerRing L I w :=
  TowerAlgHomRepresentabilityR7.equiv F L (BaseRing F L I w h)
    (GeneralLinearCentralizerCoordinateR6.CentralizerRing L I w)
    (fun A _ _ _ _ => homEquiv F L I w h e he hh hDescent A)
    (fun A C _ _ _ _ _ _ _ _ f g => homEquiv_naturality F L I w h e he hh hDescent A C f g)

theorem homEquiv_equiv :
    homEquiv F L I w h e he hh hDescent
      (GeneralLinearCentralizerCoordinateR6.CentralizerRing L I w)
      (equiv F L I w h e he hh hDescent).toAlgHom=
        AlgHom.id L (GeneralLinearCentralizerCoordinateR6.CentralizerRing L I w) := by
  change (homEquiv F L I w h e he hh hDescent _)
    ((homEquiv F L I w h e he hh hDescent _).symm _)=_
  exact Equiv.apply_symm_apply _ _

variable (A : Type v) [CommRing A] [Algebra F A] [Algebra L A] [IsScalarTower F L A]

theorem homEquiv_precompose (f : GeneralLinearCentralizerCoordinateR6.CentralizerRing L I w →ₐ[L] A) :
    homEquiv F L I w h e he hh hDescent A
      (f.comp (equiv F L I w h e he hh hDescent).toAlgHom)=f := by
  rw [homEquiv_naturality,homEquiv_equiv]
  rfl

theorem matrix_diagram (f : GeneralLinearCentralizerCoordinateR6.CentralizerRing L I w →ₐ[L] A) :
    (MatrixSubalgebraUnitCoordinateR7.toPoints F I (rationalAlgebra L I w h F)
      (restrict F L I w h A (f.comp (equiv F L I w h e he hh hDescent).toAlgHom))).val=
      (baseMatrix I A L h)*(GeneralLinearCentralizerCoordinateR6.toCentralizer L I w f).val*
        (baseMatrix I A L h)⁻¹ := by
  have hm := homEquiv_matrix F L I w h e he hh hDescent A
    (f.comp (equiv F L I w h e he hh hDescent).toAlgHom)
  rw [homEquiv_precompose] at hm
  calc
    _=(baseMatrix I A L h)*((baseMatrix I A L h)⁻¹*
      (MatrixSubalgebraUnitCoordinateR7.toPoints F I (rationalAlgebra L I w h F)
        (restrict F L I w h A (f.comp (equiv F L I w h e he hh hDescent).toAlgHom))).val*
      (baseMatrix I A L h))*(baseMatrix I A L h)⁻¹ := by simp [mul_assoc]
    _=_ := by rw [←hm]

theorem determinant_diagram (f : GeneralLinearCentralizerCoordinateR6.CentralizerRing L I w →ₐ[L] A) :
    GeneralLinearGroup.det (MatrixSubalgebraUnitCoordinateR7.toPoints F I (rationalAlgebra L I w h F)
      (restrict F L I w h A (f.comp (equiv F L I w h e he hh hDescent).toAlgHom))).val=
      GeneralLinearGroup.det (GeneralLinearCentralizerCoordinateR6.toCentralizer L I w f).val := by
  rw [matrix_diagram,map_mul,map_mul,map_inv]
  simp [mul_comm,mul_left_comm,mul_assoc]

end Feit.ConjugateWeightCoordinateBaseChangeR7
