import Feit.ScalarExtensionSpecIsoR7
import Feit.ConjugateWeightCoordinateBaseChangeR7
import Feit.ConjugateWeightSpecialBaseChangeR7
import Feit.MatrixSubalgebraUnitSchemeR7
import Feit.MatrixSubalgebraSpecialSchemeR7
import Feit.GeneralLinearCentralizerSchemeR6
import Feit.SpecialLinearCentralizerSchemeR6

/-! Literal pullbacks of the actual rational unit and determinant-one schemes
are isomorphic over Spec L to the actual weight-centralizer schemes. The ring
isomorphisms are the previously constructed SAME-h coordinate comparisons.
This module asserts underlying scheme isomorphisms, not group compatibility. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.ConjugateWeightSchemeBaseChangeR7
open Matrix ConjugateWeightRationalAlgebraR7
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3

universe u
variable (F L I : Type u) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (h : GeneralLinearGroup I L)
  (e : Equiv.Perm I) (he : ∀i j,w (e i)=w (e j) ↔w i=w j)
  (hh : coefficients (qFrobeniusEquiv F L) h=h*permutationUnit L e)
  (hDescent : AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L I)

def unitPullback : Over (Spec (CommRingCat.of L)) :=
  Over.mk (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap F L)))
    (MatrixSubalgebraUnitSchemeR7.unitGroup F I (rationalAlgebra L I w h F)).X.hom)

def unitIso : unitPullback F L I w h ≅
    (GeneralLinearCentralizerSchemeR6.centralizerGroup L I w).X :=
  ScalarExtensionSpecIsoR7.overIso F L
    (ConjugateWeightCoordinatePointsR7.RationalRing F L I w h)
    (GeneralLinearCentralizerCoordinateR6.CentralizerRing L I w)
    (ConjugateWeightCoordinateBaseChangeR7.equiv F L I w h e he hh hDescent)

theorem unitIso_underlying : (unitIso F L I w h e he hh hDescent).hom.left=
    (pullbackSpecIso F L (ConjugateWeightCoordinatePointsR7.RationalRing F L I w h)).hom ≫
      Spec.map (CommRingCat.ofHom
        (ConjugateWeightCoordinateBaseChangeR7.equiv F L I w h e he hh hDescent).symm.toRingHom) := rfl

theorem unitIso_projection :
    (unitIso F L I w h e he hh hDescent).hom.left ≫
      (GeneralLinearCentralizerSchemeR6.centralizerGroup L I w).X.hom=
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap F L)))
          (MatrixSubalgebraUnitSchemeR7.unitGroup F I (rationalAlgebra L I w h F)).X.hom :=
  (unitIso F L I w h e he hh hDescent).hom.w

def specialPullback : Over (Spec (CommRingCat.of L)) :=
  Over.mk (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap F L)))
    (MatrixSubalgebraSpecialSchemeR7.specialGroup F I (rationalAlgebra L I w h F)).X.hom)

def specialIso : specialPullback F L I w h ≅
    (SpecialLinearCentralizerSchemeR6.specialGroup L I w).X :=
  ScalarExtensionSpecIsoR7.overIso F L
    (ConjugateWeightSpecialPointsR7.RationalRing F L I w h)
    (SpecialLinearCentralizerCoordinateR6.SpecialRing L I w)
    (ConjugateWeightSpecialBaseChangeR7.equiv F L I w h e he hh hDescent)

theorem specialIso_underlying : (specialIso F L I w h e he hh hDescent).hom.left=
    (pullbackSpecIso F L (ConjugateWeightSpecialPointsR7.RationalRing F L I w h)).hom ≫
      Spec.map (CommRingCat.ofHom
        (ConjugateWeightSpecialBaseChangeR7.equiv F L I w h e he hh hDescent).symm.toRingHom) := rfl

theorem specialIso_projection :
    (specialIso F L I w h e he hh hDescent).hom.left ≫
      (SpecialLinearCentralizerSchemeR6.specialGroup L I w).X.hom=
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap F L)))
          (MatrixSubalgebraSpecialSchemeR7.specialGroup F I (rationalAlgebra L I w h F)).X.hom :=
  (specialIso F L I w h e he hh hDescent).hom.w

end Feit.ConjugateWeightSchemeBaseChangeR7
