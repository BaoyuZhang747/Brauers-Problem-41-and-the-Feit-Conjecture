import Feit.HallLittlewoodMonomialTriangularityR6
import Feit.FiniteTriangularCoordinateBoundsR6
import Feit.FiniteAdamsProductSupportR6

/-! Genuine HL coordinates of an actual polynomial whose nonzero monomials
satisfy a proved prefix bound. Dominance vanishing and the top coordinate are
derived by triangular inversion. No product, multiplicity or eta value is an
input. The precise old polynomial inputs remain named explicit hypotheses. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.HallLittlewoodBoundedCoordinatesR6
open MvPolynomial FiniteHomogeneousSymmetricR3 FiniteShapeDominanceR3
open HallLittlewoodFractionR3 HallLittlewoodIntegralBasisInputR3
open HallLittlewoodSchurTriangularityR3 SchurMonomialTriangularityInputR6
open HallLittlewoodMonomialTriangularityR6 FiniteAdamsProductSupportR6

variable (R : Type*) [CommRing R] {n d : ℕ}

def rowCoefficient (μ : Shapes n d) : space R n d →ₗ[R] R :=
  (lcoeff R (rowExponent μ)).comp (space R n d).subtype

@[simp] theorem rowCoefficient_apply (μ : Shapes n d) (p : space R n d) :
    rowCoefficient R μ p = p.val.coeff (rowExponent μ) := rfl

theorem dominates_iff_prefixLE (ν μ : Shapes n d) :
    Dominates ν μ ↔ PrefixLE (rowExponent μ) (rowExponent ν) := by
  rfl

theorem rowCoefficient_eq_zero_of_bounded (p : space R n d) (a μ : Shapes n d)
    (hp : BoundedBy p.val (rowExponent a)) (hdom : ¬ Dominates a μ) :
    rowCoefficient R μ p = 0 := by
  by_contra hn
  exact hdom ((dominates_iff_prefixLE a μ).mpr (hp (rowExponent μ) hn))

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (ht : SchurTriangularityInput h) (hm : SchurMonomialTriangularityInput)
  (f : Coeff →+* R)
include ht hm

theorem coefficient_eq_zero (p : space R n d) (a μ : Shapes n d)
    (hp : BoundedBy p.val (rowExponent a)) (hdom : ¬ Dominates a μ) :
    (SpecializedHallLittlewoodBasisR3.basis h hb f n d).repr p μ = 0 := by
  apply FiniteTriangularCoordinateBoundsR6.coordinate_eq_zero
    (SpecializedHallLittlewoodBasisR3.basis h hb f n d) (rowCoefficient R)
    (specialized_basis_diagonal hm h ht hb f)
    (specialized_basis_eq_zero hm h ht hb f) p a ?_ μ hdom
  exact fun j hj => rowCoefficient_eq_zero_of_bounded R p a j hp hj

theorem coefficient_top (p : space R n d) (a : Shapes n d)
    (hp : BoundedBy p.val (rowExponent a)) :
    (SpecializedHallLittlewoodBasisR3.basis h hb f n d).repr p a =
      p.val.coeff (rowExponent a) := by
  exact FiniteTriangularCoordinateBoundsR6.coordinate_top
    (SpecializedHallLittlewoodBasisR3.basis h hb f n d) (rowCoefficient R)
    (specialized_basis_diagonal hm h ht hb f)
    (specialized_basis_eq_zero hm h ht hb f) p a
    (fun j hj => rowCoefficient_eq_zero_of_bounded R p a j hp hj)

end Feit.HallLittlewoodBoundedCoordinatesR6
