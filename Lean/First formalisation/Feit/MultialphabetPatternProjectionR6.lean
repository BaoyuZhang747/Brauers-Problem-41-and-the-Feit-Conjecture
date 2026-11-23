import Feit.MultialphabetSupportProjectionR6

/-! Literal projection to one finite alphabet-degree pattern.  Reconstruction
uses the existing actual monomial coefficients; the resulting Hall--Littlewood
coordinate law and finite product-basis expansion are derived, not inputs.
This distinguishes a fixed scalar-fiber component from the full numerator. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MultialphabetPatternProjectionR6
open MvPolynomial MultialphabetExponentCoordinatesR3
open MultialphabetSymmetricCoordinatesR3 MultialphabetHallLittlewoodBasisR3

variable {O : Type*} [Fintype O] [DecidableEq O]
  (R : Type*) [CommRing R] (w : O → ℕ) (n N : ℕ)

def select (k : Patterns w N) (p : space R w n N) : space R w n N :=
  reconstructionVector R w n N (fun l q =>
    if l = k then coordinateMap R w n N p l q else 0)

theorem coordinates_select (k : Patterns w N) (p : space R w n N) :
    coordinateMap R w n N (select R w n N k p) =
      fun l q => if l = k then coordinateMap R w n N p l q else 0 :=
  coordinates_reconstruction R w n N _

def selectLinear (hw : ∀ o, 0 < w o) (k : Patterns w N) :
    space R w n N →ₗ[R] space R w n N where
  toFun := select R w n N k
  map_add' p q := by
    apply coordinateMap_injective R w n N hw
    rw [map_add, coordinates_select, coordinates_select, coordinates_select]
    funext l a
    by_cases he : l = k <;> simp [he]
  map_smul' c p := by
    apply coordinateMap_injective R w n N hw
    rw [map_smul, coordinates_select, coordinates_select]
    funext l a
    by_cases he : l = k <;> simp [he]

theorem select_idempotent (hw : ∀ o, 0 < w o)
    (k : Patterns w N) (p : space R w n N) :
    select R w n N k (select R w n N k p) = select R w n N k p := by
  apply coordinateMap_injective R w n N hw
  simp only [coordinates_select]
  funext l a
  by_cases he : l = k <;> simp [he]

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (f : O → HallLittlewoodFractionR3.Coeff →+* R) (hw : ∀ o, 0 < w o)

theorem basis_repr_select (k : Patterns w N) (p : space R w n N) (i : Index w n N) :
    (basis h hb R f w n N hw).repr (select R w n N k p) i =
      if i.1 = k then (basis h hb R f w n N hw).repr p i else 0 := by
  unfold basis
  simp only [Module.Basis.map_repr, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, Pi.basis_repr]
  change (blockBasis h hb R f w n N i.1).repr
    (coordinateMap R w n N (select R w n N k p) i.1) i.2 = _
  rw [coordinates_select]
  by_cases he : i.1 = k
  · simp only [he, if_true]
    rfl
  · simp only [he, if_false]
    change (blockBasis h hb R f w n N i.1).repr 0 i.2 = 0
    simp

theorem select_basis_expansion (k : Patterns w N) (p : space R w n N) :
    select R w n N k p =
      ∑ i : Index w n N, (if i.1 = k then
        (basis h hb R f w n N hw).repr p i else 0) •
          basis h hb R f w n N hw i := by
  rw [← (basis h hb R f w n N hw).sum_repr (select R w n N k p)]
  apply Finset.sum_congr rfl
  intro i _
  rw [basis_repr_select]

theorem select_product_expansion (k : Patterns w N) (p : space R w n N) :
    (select R w n N k p).val =
      ∑ i : Index w n N, (if i.1 = k then
        (basis h hb R f w n N hw).repr p i else 0) •
          ∏ o, rename (fun j => (o,j))
            (MvPolynomial.map (f o) (HallLittlewoodIntegralBasisInputR3.polynomial h (i.2 o))) := by
  rw [select_basis_expansion R w n N h hb f hw]
  simp only [Submodule.coe_sum, Submodule.coe_smul, basis_val]
  rfl

theorem normalized_repr_select (g : ℚ →+* R) (Q : ℚ) (hQ : Q ≠ 0)
    (k : Patterns w N) (p : space R w n N) (i : Index w n N) :
    (MultialphabetNormalizedBaseChangeR3.normalizedBasis h hb g w n N hw Q hQ).repr
        (select R w n N k p) i =
      if i.1 = k then
        (MultialphabetNormalizedBaseChangeR3.normalizedBasis h hb g w n N hw Q hQ).repr p i
      else 0 := by
  rw [MultialphabetNormalizedBaseChangeR3.normalizedBasis_repr,
    MultialphabetNormalizedBaseChangeR3.normalizedBasis_repr]
  unfold MultialphabetNormalizedBaseChangeR3.orbitBasis
  rw [basis_repr_select]
  split_ifs <;> simp

end Feit.MultialphabetPatternProjectionR6
