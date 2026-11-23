import Feit.SpecialLinearCentralizerSchemeR6
import Feit.ImportedAlgebraicGeometryMorphismsFiniteTypeR6
import Feit.ImportedAlgebraicGeometryMorphismsSeparatedR12
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! Finite-type, quasi-compact and separated geometry of the literal weighted
determinant-one group scheme used in the original type-A finite models.
These are applications of the existing polynomial, localization, quotient
and affine-scheme results, with no geometric conclusion as an input. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SpecialLinearWeightedFiniteGeometryR69
open GeneralLinearCoordinateAlgebraR6 GeneralLinearCentralizerCoordinateR6
open SpecialLinearCentralizerCoordinateR6 SpecialLinearCentralizerSchemeR6

variable (K I : Type) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

theorem coordinate_finiteType : Algebra.FiniteType K (SpecialRing K I w) := by
  letI : Algebra.FiniteType K (PolynomialRing K I) := inferInstance
  letI : Algebra.FiniteType K (CoordinateRing K I) := inferInstance
  letI : Algebra.FiniteType K (CentralizerRing K I w) := inferInstance
  infer_instance

theorem locallyOfFiniteType :
    LocallyOfFiniteType (specialGroup K I w).X.hom := by
  change LocallyOfFiniteType
    (Spec.map (CommRingCat.ofHom (algebraMap K (SpecialRing K I w))))
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
  exact (RingHom.finiteType_algebraMap (A := K) (B := SpecialRing K I w)).2
    (coordinate_finiteType K I w)

theorem quasiCompact : QuasiCompact (specialGroup K I w).X.hom := by
  change QuasiCompact
    (Spec.map (CommRingCat.ofHom (algebraMap K (SpecialRing K I w))))
  infer_instance

theorem closedDiagonal :
    IsClosedImmersion (pullback.diagonal (specialGroup K I w).X.hom) := by
  haveI : IsSeparated (specialGroup K I w).X.hom := by
    change IsSeparated
      (Spec.map (CommRingCat.ofHom (algebraMap K (SpecialRing K I w))))
    infer_instance
  exact IsSeparated.isClosedImmersion_diagonal (f := (specialGroup K I w).X.hom)

end Feit.SpecialLinearWeightedFiniteGeometryR69
