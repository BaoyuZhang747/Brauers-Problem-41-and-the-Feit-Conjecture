import Feit.HallLittlewoodStableCoordinatesR6
import Feit.FiniteSchurAlphabetStabilityR6

/-! Stable Schur-to-Hall--Littlewood coordinates, with both actual finite
polynomials fixed. Schur alphabet stability was proved from complete symmetric
polynomials; the one explicit old P-polynomial stability input is separate.
The integral and specialized coefficient equalities are deductions and may be
used at the concrete factor dimension in the characteristic map. -/

noncomputable section
namespace Feit.HallLittlewoodSchurStabilityR6
open FiniteHomogeneousSymmetricR3 PartitionShapeEquivalenceR3
open HallLittlewoodAlphabetStabilityR6 HallLittlewoodStableCoordinatesR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : ZeroAdjoiningInput h)
  {R : Type*} [CommRing R] (f : HallLittlewoodFractionR3.Coeff →+* R)
  (m n d : ℕ) (hmn : m ≤ n) (hdm : d ≤ m)

include hs in
theorem specialized_schur_coordinates
    (nu mu : PartitionJordanStringsR3.PartitionOf d) :
    SpecializedHallLittlewoodBasisR3.coefficients h hb f
      (FiniteSchurHomogeneityR3.schurVector R n d
        ((allEquiv n d (hdm.trans hmn)).symm nu))
      ((allEquiv n d (hdm.trans hmn)).symm mu) =
    SpecializedHallLittlewoodBasisR3.coefficients h hb f
      (FiniteSchurHomogeneityR3.schurVector R m d
        ((allEquiv m d hdm).symm nu))
      ((allEquiv m d hdm).symm mu) := by
  have he := coefficients_zeroTruncate h hb hs f m n d hmn hdm
    (FiniteSchurHomogeneityR3.schurVector R n d
      ((allEquiv n d (hdm.trans hmn)).symm nu))
    (FiniteSchurHomogeneityR3.schurVector R m d
      ((allEquiv m d hdm).symm nu))
    (FiniteSchurAlphabetStabilityR6.zeroTruncate_schurVector R m n d hdm hmn nu)
    ((allEquiv n d (hdm.trans hmn)).symm mu)
  simpa only [SpecializedHallLittlewoodBasisR3.coefficients,
    shapeEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] using he

omit f in
include hs in
theorem integral_schur_coordinates
    (nu mu : PartitionJordanStringsR3.PartitionOf d) :
    HallLittlewoodIntegralBasisInputR3.schurCoefficient h hb
      ((allEquiv n d (hdm.trans hmn)).symm nu)
      ((allEquiv n d (hdm.trans hmn)).symm mu) =
    HallLittlewoodIntegralBasisInputR3.schurCoefficient h hb
      ((allEquiv m d hdm).symm nu)
      ((allEquiv m d hdm).symm mu) := by
  have he := specialized_schur_coordinates h hb hs
    (RingHom.id HallLittlewoodFractionR3.Coeff) m n d hmn hdm nu mu
  simpa only [SpecializedHallLittlewoodBasisR3.schur_coefficients, RingHom.id_apply] using he

end Feit.HallLittlewoodSchurStabilityR6
