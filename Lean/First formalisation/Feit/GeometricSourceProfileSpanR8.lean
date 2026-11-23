import Feit.FiniteNewtonProductProfilesR8
import Feit.GeometricSourceProfileFourierValuesR8

/-! The original full-dual Schur numerator is a finite linear combination
of actual Fourier torus profiles with exactly the same local sizes. This
is proved from the rational Newton recursion. The unitary positive-character
sign is retained. No toral-column or series statement is supplied. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.GeometricSourceProfileSpanR8
open GeometricSourceTorusTermsR6 FiniteTorusDualLabelsR3
open FiniteScalarFrobeniusOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteMatrixPrimaryOrbitsR3 FiniteDualOrbitPowersR3
open FiniteNewtonProductProfilesR8 FiniteNewtonProfileSpanR8
open PartitionShapeEquivalenceR3

variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

theorem linear_polynomial_expansion (lam : LinearLabels F L n) :
    ∃ c : Profile (scalarFrobenius F L) (commonLevel n) n lam → ℂ,
      (∑ gamma, c gamma • GeometricSourceProfileFourierValuesR8.linearExpression F L n
        (profileLabel _ _ _ lam gamma)) =
          FiniteDualSchurPolynomialsR3.linearExpression F L n lam := by
  obtain ⟨c,hc⟩ := product_expansion (linearPower F L n)
    (fun o => (lam.val o).transpose) (fun o => (lam.val o).card)
    (fun o => card_transpose (lam.val o))
  refine ⟨fun gamma => algebraMap ℚ ℂ (c gamma), ?_⟩
  simpa only [GeometricSourceProfileFourierValuesR8.linearExpression_product,
    GeometricSourceTorusTermsR6.profileLabel, GeometricSourceTorusTermsR6.Cycle, Fintype.prod_sigma, cycleLength, profileLabel_apply, rowProduct,
    IsScalarTower.algebraMap_smul, FiniteDualSchurPolynomialsR3.linearExpression,
    FiniteDualSchurPolynomialsR3.linearSchur] using hc

theorem unitary_unsigned_polynomial_expansion (lam : UnitaryLabels F L n) :
    ∃ c : Profile (inverseFrobenius F L) (commonLevel n) n lam → ℂ,
      (∑ gamma, c gamma • GeometricSourceProfileFourierValuesR8.unitaryExpression F L n
        (profileLabel _ _ _ lam gamma)) =
          FiniteDualSchurPolynomialsR3.unitarySchurProduct F L n lam := by
  obtain ⟨c,hc⟩ := product_expansion (unitaryPower F L n)
    (fun o => (lam.val o).transpose) (fun o => (lam.val o).card)
    (fun o => card_transpose (lam.val o))
  refine ⟨fun gamma => algebraMap ℚ ℂ (c gamma), ?_⟩
  simpa only [GeometricSourceProfileFourierValuesR8.unitaryExpression_product,
    GeometricSourceTorusTermsR6.profileLabel, GeometricSourceTorusTermsR6.Cycle, Fintype.prod_sigma, cycleLength, profileLabel_apply, rowProduct,
    IsScalarTower.algebraMap_smul, FiniteDualSchurPolynomialsR3.unitarySchurProduct,
    FiniteDualSchurPolynomialsR3.unitarySchur] using hc

theorem unitary_polynomial_expansion (lam : UnitaryLabels F L n) :
    ∃ c : Profile (inverseFrobenius F L) (commonLevel n) n lam → ℂ,
      (∑ gamma, c gamma • GeometricSourceProfileFourierValuesR8.unitaryExpression F L n
        (profileLabel _ _ _ lam gamma)) =
          FiniteDualSchurPolynomialsR3.unitaryExpression F L n lam := by
  obtain ⟨c,hc⟩ := unitary_unsigned_polynomial_expansion F L n lam
  refine ⟨fun gamma => (-1 : ℂ) ^ FiniteDualSchurPolynomialsR3.unitarySignExponent F L n lam *
    c gamma, ?_⟩
  rw [FiniteDualSchurPolynomialsR3.unitaryExpression, ← hc, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro gamma _
  exact mul_smul _ _ _

theorem linear_vector_expansion (lam : LinearLabels F L n) :
    ∃ c : Profile (scalarFrobenius F L) (commonLevel n) n lam → ℂ,
      (∑ gamma, c gamma • GeometricSourceProfileFourierValuesR8.linearVector F L n
        (profileLabel _ _ _ lam gamma)) =
          FiniteDualSchurPolynomialsR3.linearVector F L n lam := by
  obtain ⟨c,hc⟩ := linear_polynomial_expansion F L n lam
  refine ⟨c, ?_⟩
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul,
    GeometricSourceProfileFourierValuesR8.linearVector_val]
  exact hc

theorem unitary_vector_expansion (lam : UnitaryLabels F L n) :
    ∃ c : Profile (inverseFrobenius F L) (commonLevel n) n lam → ℂ,
      (∑ gamma, c gamma • GeometricSourceProfileFourierValuesR8.unitaryVector F L n
        (profileLabel _ _ _ lam gamma)) =
          FiniteDualSchurPolynomialsR3.unitaryVector F L n lam := by
  obtain ⟨c,hc⟩ := unitary_polynomial_expansion F L n lam
  refine ⟨c, ?_⟩
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul,
    GeometricSourceProfileFourierValuesR8.unitaryVector_val]
  exact hc

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

theorem linear_coordinate_expansion (lam : LinearLabels F L n) :
    ∃ c : Profile (scalarFrobenius F L) (commonLevel n) n lam → ℂ,
      ∀ i, (∑ gamma, c gamma * GeometricSourceProfileFourierValuesR8.linearCoordinate
        h hb F L n (profileLabel _ _ _ lam gamma) i) =
          FiniteDualGreenCoordinatesR3.linearCoordinate h hb F L n lam i := by
  obtain ⟨c,hc⟩ := linear_vector_expansion F L n lam
  refine ⟨c, fun i => ?_⟩
  have he := congrArg (fun v => (FiniteDualGreenCoordinatesR3.linearBasis h hb F L n).repr v i) hc
  simpa only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    GeometricSourceProfileFourierValuesR8.linearCoordinate,
    FiniteDualGreenCoordinatesR3.linearCoordinate] using he

theorem unitary_coordinate_expansion (lam : UnitaryLabels F L n) :
    ∃ c : Profile (inverseFrobenius F L) (commonLevel n) n lam → ℂ,
      ∀ i, (∑ gamma, c gamma * GeometricSourceProfileFourierValuesR8.unitaryCoordinate
        h hb F L n (profileLabel _ _ _ lam gamma) i) =
          FiniteDualGreenCoordinatesR3.unitaryCoordinate h hb F L n lam i := by
  obtain ⟨c,hc⟩ := unitary_vector_expansion F L n lam
  refine ⟨c, fun i => ?_⟩
  have he := congrArg (fun v => (FiniteDualGreenCoordinatesR3.unitaryBasis h hb F L n).repr v i) hc
  simpa only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    GeometricSourceProfileFourierValuesR8.unitaryCoordinate,
    FiniteDualGreenCoordinatesR3.unitaryCoordinate] using he

end Feit.GeometricSourceProfileSpanR8
