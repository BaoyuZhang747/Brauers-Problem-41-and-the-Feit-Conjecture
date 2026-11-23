import Feit.ScalarExtensionHopfPullbackR7
import Feit.ConjugateWeightHopfGroupBaseChangeR7

/-! Actual categorical base change of the original rational unit and
determinant-one group schemes. The maps preserve the existing group laws;
their underlying scheme maps are the previously proved SAME-h maps, with
the explicit pullback symmetry required by Over.pullback's convention. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.ConjugateWeightGroupPullbackR7
open Matrix ConjugateWeightRationalAlgebraR7
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3
universe u
variable (F L I : Type u) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (h : GeneralLinearGroup I L)
  (e : Equiv.Perm I) (he : ∀i j,w (e i)=w (e j) ↔w i=w j)
  (hh : coefficients (qFrobeniusEquiv F L) h=h*permutationUnit L e)
  (hDescent : AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L I)

def unitPullbackGroup : Grp (Over (Spec (CommRingCat.of L))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp.obj
    (MatrixSubalgebraUnitSchemeR7.unitGroup F I (rationalAlgebra L I w h F))

def unitIso : unitPullbackGroup F L I w h ≅
    GeneralLinearCentralizerSchemeR6.centralizerGroup L I w :=
  ScalarExtensionHopfPullbackR7.groupIso F L
    (ConjugateWeightCoordinatePointsR7.RationalRing F L I w h) ≪≫
      ConjugateWeightHopfGroupBaseChangeR7.unitGroupIso F L I w h e he hh hDescent

theorem unitIso_underlying : (unitIso F L I w h e he hh hDescent).hom.hom.hom.left=
    (pullbackSymmetry ..).hom ≫
      (ConjugateWeightSchemeBaseChangeR7.unitIso F L I w h e he hh hDescent).hom.left := by
  change ((_ ≫ _) ≫ _)=(_ ≫ (_ ≫ _))
  rw [Category.assoc]
  rfl

theorem unitIso_projection : (unitIso F L I w h e he hh hDescent).hom.hom.hom.left ≫
    (GeneralLinearCentralizerSchemeR6.centralizerGroup L I w).X.hom=
      pullback.snd
        (MatrixSubalgebraUnitSchemeR7.unitGroup F I (rationalAlgebra L I w h F)).X.hom
        (Spec.map (CommRingCat.ofHom (algebraMap F L))) :=
  (unitIso F L I w h e he hh hDescent).hom.hom.hom.w

theorem unitIso_inverse :
    GrpObj.inv (X := (unitPullbackGroup F L I w h).X) ≫
      (unitIso F L I w h e he hh hDescent).hom.hom.hom=
    (unitIso F L I w h e he hh hDescent).hom.hom.hom ≫
      GrpObj.inv (X := (GeneralLinearCentralizerSchemeR6.centralizerGroup L I w).X) :=
  GrpObj.inv_hom _

def specialPullbackGroup : Grp (Over (Spec (CommRingCat.of L))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp.obj
    (MatrixSubalgebraSpecialSchemeR7.specialGroup F I (rationalAlgebra L I w h F))

def specialIso : specialPullbackGroup F L I w h ≅
    SpecialLinearCentralizerSchemeR6.specialGroup L I w :=
  ScalarExtensionHopfPullbackR7.groupIso F L
    (ConjugateWeightSpecialPointsR7.RationalRing F L I w h) ≪≫
      ConjugateWeightHopfGroupBaseChangeR7.specialGroupIso F L I w h e he hh hDescent

theorem specialIso_underlying : (specialIso F L I w h e he hh hDescent).hom.hom.hom.left=
    (pullbackSymmetry ..).hom ≫
      (ConjugateWeightSchemeBaseChangeR7.specialIso F L I w h e he hh hDescent).hom.left := by
  change ((_ ≫ _) ≫ _)=(_ ≫ (_ ≫ _))
  rw [Category.assoc]
  rfl

theorem specialIso_projection : (specialIso F L I w h e he hh hDescent).hom.hom.hom.left ≫
    (SpecialLinearCentralizerSchemeR6.specialGroup L I w).X.hom=
      pullback.snd
        (MatrixSubalgebraSpecialSchemeR7.specialGroup F I (rationalAlgebra L I w h F)).X.hom
        (Spec.map (CommRingCat.ofHom (algebraMap F L))) :=
  (specialIso F L I w h e he hh hDescent).hom.hom.hom.w

theorem specialIso_inverse :
    GrpObj.inv (X := (specialPullbackGroup F L I w h).X) ≫
      (specialIso F L I w h e he hh hDescent).hom.hom.hom=
    (specialIso F L I w h e he hh hDescent).hom.hom.hom ≫
      GrpObj.inv (X := (SpecialLinearCentralizerSchemeR6.specialGroup L I w).X) :=
  GrpObj.inv_hom _

end Feit.ConjugateWeightGroupPullbackR7
