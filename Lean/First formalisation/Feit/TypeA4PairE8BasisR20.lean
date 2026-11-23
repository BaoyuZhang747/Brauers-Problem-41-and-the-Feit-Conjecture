import Feit.TypeA4PairGlueCoordinatesR20
import Feit.TypeA4PairGlueFormR20
import Feit.TypeA4CanonicalBasisR20
import Feit.TypeA4CanonicalMetricR20
import Mathlib.LinearAlgebra.Basis.Defs

/-! An actual integral basis of the original glued character quotient has the
existing E8 Cartan Gram matrix. Both the carrier and form are those constructed
from the original two A4 weight quotients. No lattice recognition is assumed. -/
noncomputable section
namespace Feit.TypeA4PairE8BasisR20
open Module
open TypeA4PairGlueLatticeR20 TypeA4PairGlueCoordinatesR20
open TypeA4PairGlueFormR20 TypeA4PairCartanCertificateR20

theorem pairForm_coordinates (x y : WeightPair) :
    pairForm x y =
      TypeA4CanonicalMetricR20.form (pairCoordinates x) (pairCoordinates y) := by
  simp only [pairForm, TypeA4LatticeCoordinatesR20.form_coordinates,
    TypeA4CanonicalMetricR20.form, pairCoordinates_left, pairCoordinates_right]

def basisEquiv : (Fin 8 → ℤ) ≃ₗ[ℤ] glued :=
  TypeA4CanonicalBasisR20.basisEquiv.trans glueEquiv.symm.toIntLinearEquiv

theorem basisEquiv_coordinates (a : Fin 8 → ℤ) :
    pairCoordinates (basisEquiv a).val =
      (TypeA4CanonicalBasisR20.basisEquiv a).val := by
  change pairCoordinates
    (pairCoordinates.symm (TypeA4CanonicalBasisR20.basisEquiv a).val) = _
  exact pairCoordinates.apply_symm_apply _

/-- The basis is constructed on the original glue subgroup, over the integers. -/
def rootBasis : Basis (Fin 8) ℤ glued :=
  Basis.ofEquivFun basisEquiv.symm

theorem rootBasis_apply (i : Fin 8) :
    rootBasis i = basisEquiv (Pi.single i 1) := by
  change (Basis.ofEquivFun basisEquiv.symm : Fin 8 → glued) i = _
  rw [Basis.coe_ofEquivFun]
  rfl

theorem rootBasis_coordinates (i : Fin 8) :
    pairCoordinates (rootBasis i).val = canonicalRows i := by
  rw [rootBasis_apply, basisEquiv_coordinates,
    TypeA4CanonicalBasisR20.basisEquiv_single]

theorem rootBasis_gram (i j : Fin 8) :
    pairForm (rootBasis i).val (rootBasis j).val = (CartanMatrix.E₈ i j : ℚ) := by
  rw [pairForm_coordinates, rootBasis_coordinates, rootBasis_coordinates]
  exact TypeA4CanonicalMetricR20.canonical_rows_gram i j

theorem rootBasis_norm (i : Fin 8) :
    pairForm (rootBasis i).val (rootBasis i).val = 2 := by
  have hdiag : CartanMatrix.E₈ i i = 2 := by
    fin_cases i <;> decide
  rw [rootBasis_gram, hdiag]
  norm_num

end Feit.TypeA4PairE8BasisR20
