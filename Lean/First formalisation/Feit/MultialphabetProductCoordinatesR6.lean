import Feit.MultialphabetNormalizedBaseChangeR3

/-! Literal product polynomials have product coordinates in the already
constructed multialphabet Hall--Littlewood basis. Other degree patterns have
zero coordinate. The normalized statement retains the exact Q statistic,
including negative Q; no tensor-coordinate or coefficient premise is given. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.MultialphabetProductCoordinatesR6
open MultialphabetHallLittlewoodBasisR3 MultialphabetExponentCoordinatesR3
open MultialphabetSymmetricCoordinatesR3 MultialphabetSymmetricProductR3
open FiniteHomogeneousSymmetricR3

variable {O : Type*} [Fintype O] [DecidableEq O]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (R : Type*) [CommRing R] (f : O → HallLittlewoodFractionR3.Coeff →+* R)
  (w : O → ℕ) (n N : ℕ) (hw : ∀ o, 0 < w o)

theorem basis_repr_product (k : Patterns w N)
    (p : ∀ o, FiniteHomogeneousSymmetricR3.space R n (k.val o).val)
    (i : ∀ o, Shapes n (k.val o).val) :
    (basis h hb R f w n N hw).repr (vector R w n N k p) ⟨k,i⟩ =
      ∏ o, (SpecializedHallLittlewoodBasisR3.basis h hb (f o) n _).repr (p o) (i o) := by
  unfold basis
  simp only [Module.Basis.map_repr, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, Pi.basis_repr]
  change (blockBasis h hb R f w n N k).repr
    (coordinateMap R w n N (vector R w n N k p) k) i = _
  rw [coordinates_vector]
  simp only [Pi.single_eq_same]
  rw [blockBasis]
  change (FiniteProductFunctionBasisR3.basis (localBasis h hb R f w n N k)).repr
    (fun a => ∏ o, SymmetricMonomialOrbitCoordinatesR3.coordinateEquiv R n _ (p o) (a o)) i = _
  rw [FiniteProductFunctionBasisR3.basis_repr_product]
  apply Finset.prod_congr rfl
  intro o _
  simp only [localBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

theorem basis_repr_product_off (k : Patterns w N)
    (p : ∀ o, FiniteHomogeneousSymmetricR3.space R n (k.val o).val)
    (i : Index w n N) (hi : i.1 ≠ k) :
    (basis h hb R f w n N hw).repr (vector R w n N k p) i = 0 := by
  unfold basis
  simp only [Module.Basis.map_repr, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, Pi.basis_repr]
  change (blockBasis h hb R f w n N i.1).repr
    (coordinateMap R w n N (vector R w n N k p) i.1) i.2 = 0
  rw [coordinates_vector, Pi.single_eq_of_ne hi]
  simp

variable (g : ℚ →+* R) (Q : ℚ) (hQ : Q ≠ 0)

omit f in
theorem normalized_repr_product (k : Patterns w N)
    (p : ∀ o, FiniteHomogeneousSymmetricR3.space R n (k.val o).val)
    (i : ∀ o, Shapes n (k.val o).val) :
    (MultialphabetNormalizedBaseChangeR3.normalizedBasis h hb g w n N hw Q hQ).repr
      (vector R w n N k p) ⟨k,i⟩ =
      g (Q ^ CharacteristicBasisNormalizationR3.weightedStatistic w
        (MultialphabetNormalizedBaseChangeR3.labels w n N ⟨k,i⟩)) *
      ∏ o, (SpecializedHallLittlewoodBasisR3.basis h hb
        (g.comp (SpecializedHallLittlewoodBasisR3.parameterEvaluation (Q ^ w o)⁻¹)) n _).repr
          (p o) (i o) := by
  rw [MultialphabetNormalizedBaseChangeR3.normalizedBasis_repr]
  unfold MultialphabetNormalizedBaseChangeR3.orbitBasis
  rw [basis_repr_product]

omit f in
theorem normalized_repr_product_off (k : Patterns w N)
    (p : ∀ o, FiniteHomogeneousSymmetricR3.space R n (k.val o).val)
    (i : Index w n N) (hi : i.1 ≠ k) :
    (MultialphabetNormalizedBaseChangeR3.normalizedBasis h hb g w n N hw Q hQ).repr
      (vector R w n N k p) i = 0 := by
  rw [MultialphabetNormalizedBaseChangeR3.normalizedBasis_repr]
  unfold MultialphabetNormalizedBaseChangeR3.orbitBasis
  rw [basis_repr_product_off h hb R _ w n N hw k p i hi, mul_zero]

end Feit.MultialphabetProductCoordinatesR6
