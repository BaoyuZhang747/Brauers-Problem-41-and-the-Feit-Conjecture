import Feit.ConjugateWeightUnitHopfBaseChangeR7
import Feit.ConjugateWeightSpecialHopfBaseChangeR7
import Feit.ScalarExtensionHopfSpecR7
import Feit.ConjugateWeightSchemeBaseChangeR7

/-! Actual group isomorphisms for the original scalar-extended Hopf coordinate
algebras, after the concrete counit/comultiplication squares have been proved.
Their underlying maps are exactly the previously constructed scheme maps.
Identification with the separate Over.pullback.mapGrp law is not asserted here. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.ConjugateWeightHopfGroupBaseChangeR7
open Matrix ConjugateWeightRationalAlgebraR7
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3
universe u
variable (F L I : Type u) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (h : GeneralLinearGroup I L)
  (e : Equiv.Perm I) (he : ∀i j,w (e i)=w (e j) ↔w i=w j)
  (hh : coefficients (qFrobeniusEquiv F L) h=h*permutationUnit L e)
  (hDescent : AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L I)

def unitTensorGroup : Grp (Over (Spec (CommRingCat.of L))) :=
  ScalarExtensionHopfSpecR7.tensorGroup F L
    (ConjugateWeightCoordinatePointsR7.RationalRing F L I w h)

def unitGroupIso : unitTensorGroup F L I w h ≅
    GeneralLinearCentralizerSchemeR6.centralizerGroup L I w :=
  ScalarExtensionHopfSpecR7.groupIso F L
    (ConjugateWeightCoordinatePointsR7.RationalRing F L I w h)
    (GeneralLinearCentralizerCoordinateR6.CentralizerRing L I w)
    (ConjugateWeightUnitHopfBaseChangeR7.equiv F L I w h e he hh hDescent)

theorem unitGroupIso_underlying : (unitGroupIso F L I w h e he hh hDescent).hom.hom.hom.left=
    Spec.map (CommRingCat.ofHom
      (ConjugateWeightCoordinateBaseChangeR7.equiv F L I w h e he hh hDescent).symm.toRingHom) := rfl

theorem unitPullback_factorization :
    (ConjugateWeightSchemeBaseChangeR7.unitIso F L I w h e he hh hDescent).hom.left=
      (pullbackSpecIso F L (ConjugateWeightCoordinatePointsR7.RationalRing F L I w h)).hom ≫
        (unitGroupIso F L I w h e he hh hDescent).hom.hom.hom.left := rfl

def specialTensorGroup : Grp (Over (Spec (CommRingCat.of L))) :=
  ScalarExtensionHopfSpecR7.tensorGroup F L
    (ConjugateWeightSpecialPointsR7.RationalRing F L I w h)

def specialGroupIso : specialTensorGroup F L I w h ≅
    SpecialLinearCentralizerSchemeR6.specialGroup L I w :=
  ScalarExtensionHopfSpecR7.groupIso F L
    (ConjugateWeightSpecialPointsR7.RationalRing F L I w h)
    (SpecialLinearCentralizerCoordinateR6.SpecialRing L I w)
    (ConjugateWeightSpecialHopfBaseChangeR7.equiv F L I w h e he hh hDescent)

theorem specialGroupIso_underlying : (specialGroupIso F L I w h e he hh hDescent).hom.hom.hom.left=
    Spec.map (CommRingCat.ofHom
      (ConjugateWeightSpecialBaseChangeR7.equiv F L I w h e he hh hDescent).symm.toRingHom) := rfl

theorem specialPullback_factorization :
    (ConjugateWeightSchemeBaseChangeR7.specialIso F L I w h e he hh hDescent).hom.left=
      (pullbackSpecIso F L (ConjugateWeightSpecialPointsR7.RationalRing F L I w h)).hom ≫
        (specialGroupIso F L I w h e he hh hDescent).hom.hom.hom.left := rfl

end Feit.ConjugateWeightHopfGroupBaseChangeR7
