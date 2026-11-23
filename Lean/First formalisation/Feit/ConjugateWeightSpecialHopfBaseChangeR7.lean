import Feit.ScalarExtensionBialgebraMapR7
import Feit.ConjugateWeightSpecialBaseChangeR7
import Feit.MatrixSubalgebraSpecialHopfR7
import Feit.SpecialLinearCentralizerHopfR6

/-! The actual SAME-h coordinate isomorphism preserves the scalar-extended
counit and comultiplication. Both squares follow from multiplication of the
literal matrix points; no bialgebra or group-compatibility premise is supplied. -/

noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
open Bialgebra
namespace Feit.ConjugateWeightSpecialHopfBaseChangeR7
open Matrix ConjugateWeightRationalAlgebraR7 ConjugateWeightBaseChangeR7
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3
open ScalarExtensionBialgebraMapR7

universe u
variable (F L I : Type u) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (h : GeneralLinearGroup I L)
  (e : Equiv.Perm I) (he : ∀i j,w (e i)=w (e j) ↔w i=w j)
  (hh : coefficients (qFrobeniusEquiv F L) h=h*permutationUnit L e)
  (hDescent : AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L I)

local notation "R" => ConjugateWeightSpecialPointsR7.RationalRing F L I w h
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L I w
local notation "E" => ConjugateWeightSpecialBaseChangeR7.equiv F L I w h e he hh hDescent
local notation "B" => rationalAlgebra L I w h F

@[reducible] local instance sourceHopf : HopfAlgebra F R := MatrixSubalgebraSpecialHopfR7.coordinateHopf F I B
@[reducible] local instance targetCommRing : CommRing S := inferInstanceAs (CommRing (SpecialLinearCentralizerCoordinateR6.SpecialRing L I w))
@[reducible] local instance targetHopf : HopfAlgebra L S := SpecialLinearCentralizerHopfR6.coordinateHopf L I w
@[reducible] local instance tensorHopf : HopfAlgebra L (L ⊗[F] R) := inferInstance
local instance targetTower : IsScalarTower F L S := inferInstance

theorem counit_square : restriction F L R L ((counitAlgHom L S).comp (E).toAlgHom)=
    (Algebra.ofId F L).comp (counitAlgHom F R) := by
  apply (MatrixSubalgebraSpecialCoordinateR7.coordinateEquiv F I B).injective
  change MatrixSubalgebraSpecialCoordinateR7.toSpecial F I B
    (ConjugateWeightSpecialPointsR7.restrict F L I w h L
      ((counitAlgHom L S).comp (E).toAlgHom))=
      MatrixSubalgebraSpecialCoordinateR7.toSpecial F I B ((Algebra.ofId F L).comp (counitAlgHom F R))
  rw [MatrixSubalgebraSpecialCoordinateR7.toSpecial_comp,MatrixSubalgebraSpecialHopfR7.counit_eq,
    MatrixSubalgebraSpecialCoordinateR7.toSpecial_fromSpecial,map_one]
  apply Subtype.ext
  apply SpecialLinearGroup.toGL_injective
  rw [ConjugateWeightSpecialBaseChangeR7.matrix_diagram,
    SpecialLinearCentralizerHopfR6.counit_eq,SpecialLinearCentralizerCoordinateR6.toSpecial_fromSpecial]
  simp

set_option maxHeartbeats 800000 in
theorem comul_square : restriction F L R (S ⊗[L] S) ((comulAlgHom L S).comp (E).toAlgHom)=
    (pair F L R S (restriction F L R S (E).toAlgHom)).comp (comulAlgHom F R) := by
  let f0 := restriction F L R S (E).toAlgHom
  have hl : (pair F L R S f0).comp
      (Algebra.TensorProduct.includeLeft : R →ₐ[F] R ⊗[F] R)=
        restriction F L R (S ⊗[L] S)
          ((Algebra.TensorProduct.includeLeft : S →ₐ[L] S ⊗[L] S).comp (E).toAlgHom) := by
    ext x
    change pair F L R S f0 (x ⊗ₜ[F] 1)=(E) (1 ⊗ₜ[F] x) ⊗ₜ[L] 1
    rw [pair_tmul]
    simp only [map_one]
    rfl
  have hr : (pair F L R S f0).comp
      (Algebra.TensorProduct.includeRight : R →ₐ[F] R ⊗[F] R)=
        restriction F L R (S ⊗[L] S)
          ((Algebra.TensorProduct.includeRight : S →ₐ[L] S ⊗[L] S).comp (E).toAlgHom) := by
    ext x
    change pair F L R S f0 (1 ⊗ₜ[F] x)=1 ⊗ₜ[L] (E) (1 ⊗ₜ[F] x)
    rw [pair_tmul]
    simp only [map_one]
    rfl
  apply (MatrixSubalgebraSpecialCoordinateR7.coordinateEquiv F I B).injective
  change MatrixSubalgebraSpecialCoordinateR7.toSpecial F I B
    (ConjugateWeightSpecialPointsR7.restrict F L I w h (S ⊗[L] S)
      ((comulAlgHom L S).comp (E).toAlgHom))=
    MatrixSubalgebraSpecialCoordinateR7.toSpecial F I B ((pair F L R S f0).comp (comulAlgHom F R))
  rw [MatrixSubalgebraSpecialCoordinateR7.toSpecial_comp,MatrixSubalgebraSpecialHopfR7.comul_eq,
    MatrixSubalgebraSpecialCoordinateR7.toSpecial_fromSpecial,map_mul]
  rw [←MatrixSubalgebraSpecialCoordinateR7.toSpecial_comp,←MatrixSubalgebraSpecialCoordinateR7.toSpecial_comp,hl,hr]
  apply Subtype.ext
  apply SpecialLinearGroup.toGL_injective
  change SpecialLinearGroup.toGL (MatrixSubalgebraSpecialCoordinateR7.toSpecial F I B
    (ConjugateWeightSpecialPointsR7.restrict F L I w h (S ⊗[L] S)
      ((comulAlgHom L S).comp (E).toAlgHom))).val=
      SpecialLinearGroup.toGL
        ((MatrixSubalgebraSpecialCoordinateR7.toSpecial F I B
          (ConjugateWeightSpecialPointsR7.restrict F L I w h (S ⊗[L] S)
            ((Algebra.TensorProduct.includeLeft : S →ₐ[L] S ⊗[L] S).comp (E).toAlgHom))).val *
         (MatrixSubalgebraSpecialCoordinateR7.toSpecial F I B
          (ConjugateWeightSpecialPointsR7.restrict F L I w h (S ⊗[L] S)
            ((Algebra.TensorProduct.includeRight : S →ₐ[L] S ⊗[L] S).comp (E).toAlgHom))).val)
  rw [map_mul]
  rw [ConjugateWeightSpecialBaseChangeR7.matrix_diagram,
    ConjugateWeightSpecialBaseChangeR7.matrix_diagram,ConjugateWeightSpecialBaseChangeR7.matrix_diagram,
    SpecialLinearCentralizerHopfR6.comul_eq,SpecialLinearCentralizerCoordinateR6.toSpecial_fromSpecial]
  simp [mul_assoc,map_mul]

def equiv : L ⊗[F] R ≃ₐc[L] S :=
  ScalarExtensionBialgebraMapR7.equiv F L R S E
    (counit_square F L I w h e he hh hDescent) (comul_square F L I w h e he hh hDescent)

theorem equiv_toAlgEquiv : (equiv F L I w h e he hh hDescent).toAlgEquiv=E := rfl

end Feit.ConjugateWeightSpecialHopfBaseChangeR7
