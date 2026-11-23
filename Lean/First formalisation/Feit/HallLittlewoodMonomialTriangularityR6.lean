import Feit.HallLittlewoodSchurTriangularityR3
import Feit.SchurMonomialTriangularityInputR6
import Feit.SpecializedHallLittlewoodBasisR3

/-! Actual Hall--Littlewood polynomials have unitriangular sorted monomial
coefficients. This is derived from the explicit published Schur expansion
and the separate exact integer Schur monomial input. No input inhabitant,
product coefficient, character identity or eta-functional value is supplied. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.HallLittlewoodMonomialTriangularityR6
open MvPolynomial HallLittlewoodFractionR3 HallLittlewoodIntegralBasisInputR3
open FiniteHomogeneousSymmetricR3 FiniteSchurHomogeneityR3 FiniteJacobiTrudiR3
open FiniteShapeDominanceR3 TriangularBasisChangeR3 HallLittlewoodSchurTriangularityR3
open SchurMonomialTriangularityInputR6

variable (hm : SchurMonomialTriangularityInput) {n d : ℕ}
include hm

theorem schur_integral_diagonal (ν : Shapes n d) :
    (schurVector Coeff n d ν).val.coeff (rowExponent ν) = 1 := by
  rw [schurVector_val, ← map_jacobiTrudi (Fin n) ℤ (Int.castRingHom Coeff),
    coeff_map, monomial_diagonal hm, map_one]

theorem schur_integral_eq_zero (ν μ : Shapes n d) (hdom : ¬ Dominates ν μ) :
    (schurVector Coeff n d ν).val.coeff (rowExponent μ) = 0 := by
  rw [schurVector_val, ← map_jacobiTrudi (Fin n) ℤ (Int.castRingHom Coeff),
    coeff_map, monomial_eq_zero hm ν μ hdom, map_zero]

variable (h : NormalizationDivisibilityInput) (ht : SchurTriangularityInput h)
include ht

theorem polynomial_diagonal (ν : Shapes n d) :
    (polynomial h ν).coeff (rowExponent ν) = 1 := by
  let t : space Coeff n d →ₗ[Coeff] Coeff :=
    (lcoeff Coeff (rowExponent ν)).comp (space Coeff n d).subtype
  have hle : lowerSpan (R:=Coeff) StrictDominance (schurVector Coeff n d) ν ≤
      LinearMap.ker t := by
    apply Submodule.span_le.mpr
    rintro _ ⟨κ, hk, rfl⟩
    change (schurVector Coeff n d κ).val.coeff (rowExponent ν) = 0
    apply schur_integral_eq_zero hm
    exact fun hd => hk.2 (dominates_antisymm hd hk.1)
  have he := hle (ht n d ν)
  change (polynomial h ν).coeff (rowExponent ν) -
    (schurVector Coeff n d ν).val.coeff (rowExponent ν) = 0 at he
  rw [schur_integral_diagonal hm ν] at he
  exact sub_eq_zero.mp he

theorem polynomial_eq_zero (ν μ : Shapes n d) (hdom : ¬ Dominates ν μ) :
    (polynomial h ν).coeff (rowExponent μ) = 0 := by
  let t : space Coeff n d →ₗ[Coeff] Coeff :=
    (lcoeff Coeff (rowExponent μ)).comp (space Coeff n d).subtype
  have hle : lowerSpan (R:=Coeff) StrictDominance (schurVector Coeff n d) ν ≤
      LinearMap.ker t := by
    apply Submodule.span_le.mpr
    rintro _ ⟨κ, hk, rfl⟩
    change (schurVector Coeff n d κ).val.coeff (rowExponent μ) = 0
    exact schur_integral_eq_zero hm κ μ (fun hd => hdom (dominates_trans hk.1 hd))
  have he := hle (ht n d ν)
  change (polynomial h ν).coeff (rowExponent μ) -
    (schurVector Coeff n d ν).val.coeff (rowExponent μ) = 0 at he
  rw [schur_integral_eq_zero hm ν μ hdom, sub_zero] at he
  exact he

variable (hb : IntegralBasisInput h) {R : Type*} [CommRing R] (f : Coeff →+* R)

theorem specialized_basis_diagonal (ν : Shapes n d) :
    (SpecializedHallLittlewoodBasisR3.basis h hb f n d ν).val.coeff (rowExponent ν) = 1 := by
  rw [SpecializedHallLittlewoodBasisR3.basis_apply, SpecializedHallLittlewoodBasisR3.vector_val,
    SpecializedHallLittlewoodBasisR3.polynomial, coeff_map, polynomial_diagonal hm h ht ν,
    map_one]

theorem specialized_basis_eq_zero (ν μ : Shapes n d) (hdom : ¬ Dominates ν μ) :
    (SpecializedHallLittlewoodBasisR3.basis h hb f n d ν).val.coeff (rowExponent μ) = 0 := by
  rw [SpecializedHallLittlewoodBasisR3.basis_apply, SpecializedHallLittlewoodBasisR3.vector_val,
    SpecializedHallLittlewoodBasisR3.polynomial, coeff_map, polynomial_eq_zero hm h ht ν μ hdom,
    map_zero]

end Feit.HallLittlewoodMonomialTriangularityR6
