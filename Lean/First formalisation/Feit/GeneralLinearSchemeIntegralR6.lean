import Feit.GeneralLinearAffineGroupR6
import Feit.ImportedAlgebraicGeometryPropertiesR6

/-! The actual GL coordinate algebra is already the localization of the matrix
polynomial ring at its determinant. Evaluation at the identity proves that the
inverted polynomial is nonzero. Consequently the actual affine GL group scheme
is integral, irreducible and connected over any integral-domain base, including
an empty matrix index. No reductivity or Levi assertion is made. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Feit.GeneralLinearSchemeIntegralR6
open GeneralLinearCoordinateAlgebraR6 GeneralLinearAffineGroupR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]

theorem generic_determinant_ne_zero [Nontrivial K] :
    Matrix.det (genericMatrix K I) ≠ 0 := by
  intro h
  have he := matrixEval_det K I (1 : Matrix.GeneralLinearGroup I K)
  rw [h, map_zero] at he
  simpa using he

instance coordinateDomain [IsDomain K] : IsDomain (CoordinateRing K I) :=
  Localization.Away.isDomain (generic_determinant_ne_zero K I)

theorem generalLinear_isIntegral [IsDomain K] :
    IsIntegral (generalLinearGroup K I).X.left := by
  change IsIntegral (Spec (CommRingCat.of (CoordinateRing K I)))
  infer_instance

theorem generalLinear_irreducible [IsDomain K] :
    IrreducibleSpace (generalLinearGroup K I).X.left := by
  let := generalLinear_isIntegral K I
  infer_instance

theorem generalLinear_connected [IsDomain K] :
    ConnectedSpace (generalLinearGroup K I).X.left := by
  let := generalLinear_irreducible K I
  infer_instance

end Feit.GeneralLinearSchemeIntegralR6
