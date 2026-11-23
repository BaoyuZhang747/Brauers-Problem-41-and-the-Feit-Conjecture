import Feit.SourceLinearUnitGroupR7
import Feit.MatrixSubalgebraSpecialSchemeR7

/-! The actual determinant-one F-group scheme of the ORIGINAL rational
matrix algebra has precisely the original rational M as its F-points.
Both the special-to-unit and ambient GL inclusion keep the same matrices. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearSpecialGroupR7
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearRationalAlgebraR7 SourceLinearRationalWeightSubgroupR6
open FiniteClassicalLangStatementR6 MatrixSubalgebraSpecialSchemeR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (hn : 0<n) (hLang : LinearStatement F L)
  (w : Index L (scalarFrobenius F L) d n lam → ℤ)

theorem points_eq_original :
    MatrixSubalgebraSpecialFunctorR7.specialPoints F (Fin n) (algebra F L d n lam hn hLang w) F=
      rationalM F L d n lam hn hLang w := by
  unfold MatrixSubalgebraSpecialFunctorR7.specialPoints
  rw [SourceLinearUnitGroupR7.points_eq_original,rationalM_eq_comap]

def originalPointEquiv :
    ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶
      (specialGroup F (Fin n) (algebra F L d n lam hn hLang w)).X) ≃*
        rationalM F L d n lam hn hLang w :=
  (pointEquiv F (Fin n) (algebra F L d n lam hn hLang w) (CommAlgCat.of F F)).trans
    (MulEquiv.subgroupCongr (points_eq_original F L d n lam hn hLang w))

theorem originalPointEquiv_unit_inclusion
    (f : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶
      (specialGroup F (Fin n) (algebra F L d n lam hn hLang w)).X) :
    (SourceLinearUnitGroupR7.originalPointEquiv F L d n lam hn hLang w
      (f ≫ (inclusion F (Fin n) (algebra F L d n lam hn hLang w)).hom.hom)).val=
      SpecialLinearGroup.toGL (originalPointEquiv F L d n lam hn hLang w f).val := by
  change (MatrixSubalgebraUnitSchemeR7.pointEquiv F (Fin n)
    (algebra F L d n lam hn hLang w) (CommAlgCat.of F F)
      (f ≫ (inclusion F (Fin n) (algebra F L d n lam hn hLang w)).hom.hom)).val=_
  rw [inclusion_point]
  rfl

theorem originalPointEquiv_ambient_matrix
    (f : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶
      (specialGroup F (Fin n) (algebra F L d n lam hn hLang w)).X) :
    GeneralLinearAffineGroupR6.pointEquiv F (Fin n) (CommAlgCat.of F F)
      ((f ≫ (inclusion F (Fin n) (algebra F L d n lam hn hLang w)).hom.hom) ≫
        (MatrixSubalgebraUnitSchemeR7.inclusion F (Fin n)
          (algebra F L d n lam hn hLang w)).hom.hom)=
      SpecialLinearGroup.toGL (originalPointEquiv F L d n lam hn hLang w f).val := by
  rw [MatrixSubalgebraUnitSchemeR7.inclusion_point,inclusion_point]
  rfl

end Feit.SourceLinearSpecialGroupR7
