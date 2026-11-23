import Feit.FiniteNewtonProductProfilesR8
import Feit.GeometricSourceProfileFourierValuesR8

/-! Direct-index profile expansion in the exact convention of original
published U/E2: profiles retain the original direct label, while the public
full Green function receives its componentwise transpose. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.GeometricSourceDirectProfileSpanR8
open GeometricSourceTorusTermsR6 FiniteTorusDualLabelsR3
open FiniteScalarFrobeniusOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteMatrixPrimaryOrbitsR3 FiniteDualOrbitPowersR3
open FiniteNewtonProductProfilesR8 FiniteNewtonProfileSpanR8
open FiniteDualSchurPolynomialsR3 FiniteDualGreenMatrixValuesR4

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

theorem linear_vector_expansion (lam : LinearLabels F L n) :
    ∃ c : Profile (scalarFrobenius F L) (commonLevel n) n lam → ℂ,
      (∑ gamma, c gamma • GeometricSourceProfileFourierValuesR8.linearVector F L n
        (profileLabel _ _ _ lam gamma)) =
          linearVector F L n (transposeLinearLabel F L n lam) := by
  obtain ⟨c,hc⟩ := product_expansion (linearPower F L n) lam.val
    (fun o => (lam.val o).card) (fun _ => rfl)
  refine ⟨fun gamma => algebraMap ℚ ℂ (c gamma), ?_⟩
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul,
    GeometricSourceProfileFourierValuesR8.linearVector_val, directLinearVector_val]
  simpa only [GeometricSourceProfileFourierValuesR8.linearExpression_product,
    GeometricSourceTorusTermsR6.profileLabel, GeometricSourceTorusTermsR6.Cycle, Fintype.prod_sigma, cycleLength, profileLabel_apply, rowProduct,
    IsScalarTower.algebraMap_smul, linearSchurProduct, linearSchur] using hc

theorem unitary_vector_expansion (lam : UnitaryLabels F L n) :
    ∃ c : Profile (inverseFrobenius F L) (commonLevel n) n lam → ℂ,
      (∑ gamma, c gamma • GeometricSourceProfileFourierValuesR8.unitaryVector F L n
        (profileLabel _ _ _ lam gamma)) =
          unitaryVector F L n (transposeUnitaryLabel F L n lam) := by
  obtain ⟨c,hc⟩ := product_expansion (unitaryPower F L n) lam.val
    (fun o => (lam.val o).card) (fun _ => rfl)
  let s : ℂ := (-1 : ℂ) ^ (n / 2 + ∑ o,
    FiniteTorusDualLabelsR3.degree (inverseFrobenius F L) (commonLevel n) ℂ n o *
      FiniteGreenAlphabetR3.partitionStatistic (lam.val o))
  have he : (∑ gamma : Profile (inverseFrobenius F L) (commonLevel n) n lam,
      algebraMap ℚ ℂ (c gamma) • GeometricSourceProfileFourierValuesR8.unitaryExpression F L n
        (profileLabel _ _ _ lam gamma)) = unitaryDirectSchurProduct F L n lam := by
    simpa only [GeometricSourceProfileFourierValuesR8.unitaryExpression_product,
      GeometricSourceTorusTermsR6.profileLabel, GeometricSourceTorusTermsR6.Cycle, Fintype.prod_sigma, cycleLength, profileLabel_apply, rowProduct,
      IsScalarTower.algebraMap_smul, unitaryDirectSchurProduct, unitarySchur] using hc
  refine ⟨fun gamma => s * algebraMap ℚ ℂ (c gamma), ?_⟩
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul,
    GeometricSourceProfileFourierValuesR8.unitaryVector_val, directUnitaryVector_val]
  change _ = s • unitaryDirectSchurProduct F L n lam
  rw [← he, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun gamma _ => mul_smul _ _ _)

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

theorem linear_coordinates (lam : LinearLabels F L n) :
    ∃ c : Profile (scalarFrobenius F L) (commonLevel n) n lam → ℂ,
      ∀ i, (∑ gamma, c gamma * GeometricSourceProfileFourierValuesR8.linearCoordinate
        h hb F L n (profileLabel _ _ _ lam gamma) i) =
          FiniteDualGreenCoordinatesR3.linearCoordinate h hb F L n
            (transposeLinearLabel F L n lam) i := by
  obtain ⟨c,hc⟩ := linear_vector_expansion F L n lam
  refine ⟨c, fun i => ?_⟩
  have he := congrArg (fun v => (FiniteDualGreenCoordinatesR3.linearBasis h hb F L n).repr v i) hc
  simpa only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    GeometricSourceProfileFourierValuesR8.linearCoordinate,
    FiniteDualGreenCoordinatesR3.linearCoordinate] using he

theorem unitary_coordinates (lam : UnitaryLabels F L n) :
    ∃ c : Profile (inverseFrobenius F L) (commonLevel n) n lam → ℂ,
      ∀ i, (∑ gamma, c gamma * GeometricSourceProfileFourierValuesR8.unitaryCoordinate
        h hb F L n (profileLabel _ _ _ lam gamma) i) =
          FiniteDualGreenCoordinatesR3.unitaryCoordinate h hb F L n
            (transposeUnitaryLabel F L n lam) i := by
  obtain ⟨c,hc⟩ := unitary_vector_expansion F L n lam
  refine ⟨c, fun i => ?_⟩
  have he := congrArg (fun v => (FiniteDualGreenCoordinatesR3.unitaryBasis h hb F L n).repr v i) hc
  simpa only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    GeometricSourceProfileFourierValuesR8.unitaryCoordinate,
    FiniteDualGreenCoordinatesR3.unitaryCoordinate] using he

variable (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

theorem linear_values {I : Type} [Fintype I] [DecidableEq I]
    (lam : LinearLabels F L (Fintype.card I)) :
    ∃ c : Profile (scalarFrobenius F L) (commonLevel (Fintype.card I)) (Fintype.card I) lam → ℂ,
      ∀ g : (Matrix I I F)ˣ,
        (∑ gamma, c gamma * GeometricSourceProfileFourierValuesR8.linearValue h hb F L hJordan
          (profileLabel _ _ _ lam gamma) g) =
            FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan
              (transposeLinearLabel F L (Fintype.card I) lam) g := by
  obtain ⟨c,hc⟩ := linear_coordinates F L (Fintype.card I) h hb lam
  exact ⟨c, fun g => hc (FinitePrimaryBasisIndicesR3.linearIndex F L hJordan g)⟩

theorem linear_valuesN (lam : LinearLabels F L n) :
    ∃ c : Profile (scalarFrobenius F L) (commonLevel n) n lam → ℂ,
      ∀ g : (Matrix (Fin n) (Fin n) F)ˣ,
        (∑ gamma, c gamma * GeometricSourceProfileFourierValuesR8.linearValueN h hb F L hJordan n
          (profileLabel _ _ _ lam gamma) g) =
            FiniteDualGreenMatrixValuesR4.linearValueN h hb F L hJordan n
              (transposeLinearLabel F L n lam) g := by
  have hexp (d : ℕ) (hd : d = Fintype.card (Fin n)) (ll : LinearLabels F L d) :
      ∃ c : Profile (scalarFrobenius F L) (commonLevel d) d ll → ℂ,
        ∀ g : (Matrix (Fin n) (Fin n) F)ˣ,
          (∑ gamma, c gamma * GeometricSourceProfileFourierValuesR8.linearValue h hb F L hJordan
            (cast (congrArg (LinearLabels F L) hd) (profileLabel _ _ _ ll gamma)) g) =
              FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan
                (cast (congrArg (LinearLabels F L) hd) (transposeLinearLabel F L d ll)) g := by
    subst d
    exact linear_values F L h hb hJordan ll
  exact hexp n (Fintype.card_fin n).symm lam

theorem unitary_values (K : Type) [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L) (lam : UnitaryLabels F L n) :
    ∃ c : Profile (inverseFrobenius F L) (commonLevel n) n lam → ℂ,
      ∀ g : CenteredStandardUnitaryGroupR3.standardGU F K hquad n,
        (∑ gamma, c gamma * GeometricSourceProfileFourierValuesR8.unitaryValue h hb F K L hquad e hJordan n
          (profileLabel _ _ _ lam gamma) g) =
            FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan n
              (transposeUnitaryLabel F L n lam) g := by
  obtain ⟨c,hc⟩ := unitary_coordinates F L n h hb lam
  exact ⟨c, fun g => hc (FiniteGreenMatrixValuesR3.standardIndex F K L hquad e hJordan n g)⟩

end Feit.GeometricSourceDirectProfileSpanR8
