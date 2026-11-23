import Feit.SourceLinearAlgebraDescentR7
import Feit.SourceLinearUnitGroupR7
import Feit.ConjugateWeightDescentPointsR7
import Feit.MatrixSubalgebraSpecialFunctorR7

/-! The ORIGINAL rational GL/SL matrix algebra groups have exactly the
SAME-h conjugated block-centralizer points after extending to EVERY
commutative L-algebra. This includes the actual represented F-inclusion;
it is not an inference from rational-point equality or density. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped Classical TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearGroupBaseChangeR7
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearRationalAlgebraR7 SourceLinearLangChoiceR6
open FiniteClassicalLangStatementR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (hn : 0<n) (hLang : LinearStatement F L)
  (hDescent : AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L (Fin n))
variable (w : ScalarLabelProjectiveCentralizerR6.Index L (scalarFrobenius F L) d n lam → ℤ)
  (hw : ∀ i j,
    w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i=w j)
  (A : Type*) [CommRing A] [Algebra F A] [Algebra L A] [IsScalarTower F L A]

include hw hDescent in
theorem unit_points_eq :
    MatrixSubalgebraUnitFunctorR7.points F A (Fin n) (algebra F L d n lam hn hLang w)=
      ConjugateWeightDescentPointsR7.centralizer L (Fin n)
        (standardWeights F L d n lam w) (conjugator F L d n lam hn hLang) A := by
  exact ConjugateWeightDescentPointsR7.unit_points_eq F L (Fin n)
    (standardWeights F L d n lam w) (conjugator F L d n lam hn hLang)
    (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam)
    (SourceStandardFrobeniusIndexR7.Linear.standardWeights_fibers F L d n lam w hw)
    (SourceStandardFrobeniusIndexR7.Linear.conjugator_coefficients F L d n lam hn hLang)
    hDescent A

include hw hDescent in
theorem special_points_eq :
    MatrixSubalgebraSpecialFunctorR7.specialPoints F (Fin n) (algebra F L d n lam hn hLang w) A=
      (ConjugateWeightDescentPointsR7.centralizer L (Fin n)
        (standardWeights F L d n lam w) (conjugator F L d n lam hn hLang) A).comap
          SpecialLinearGroup.toGL := by
  unfold MatrixSubalgebraSpecialFunctorR7.specialPoints
  rw [unit_points_eq F L d n lam hn hLang hDescent w hw A]

theorem special_points_original :
    MatrixSubalgebraSpecialFunctorR7.specialPoints F (Fin n) (algebra F L d n lam hn hLang w) F=
      SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang w := by
  unfold MatrixSubalgebraSpecialFunctorR7.specialPoints
  rw [SourceLinearUnitGroupR7.points_eq_original,
    SourceLinearRationalWeightSubgroupR6.rationalM_eq_comap]

include hw hDescent in
theorem unit_factors_iff (T : CommAlgCat F) [Algebra L T] [IsScalarTower F L T]
    (f : (algSpec (CommRingCat.of F)).obj (op T) ⟶
      (GeneralLinearAffineGroupR6.generalLinearGroup F (Fin n)).X) :
    (∃ g : (algSpec (CommRingCat.of F)).obj (op T) ⟶
        (MatrixSubalgebraUnitSchemeR7.unitGroup F (Fin n) (algebra F L d n lam hn hLang w)).X,
      g ≫ (MatrixSubalgebraUnitSchemeR7.inclusion F (Fin n)
        (algebra F L d n lam hn hLang w)).hom.hom=f) ↔
      GeneralLinearAffineGroupR6.pointEquiv F (Fin n) T f ∈
        ConjugateWeightDescentPointsR7.centralizer L (Fin n)
          (standardWeights F L d n lam w) (conjugator F L d n lam hn hLang) T := by
  rw [MatrixSubalgebraUnitSchemeR7.factors_iff,
    unit_points_eq F L d n lam hn hLang hDescent w hw T]

end Feit.SourceLinearGroupBaseChangeR7

