import Feit.SingleAlphabetGreenNormalizationR6
import Feit.UnipotentGreenSchurValuesR6
import Feit.FullGreenFormulaCharactersR4

/-! Exact normalized full-dual coefficients at an actual unipotent matrix.
The singleton primary support is derived from nilpotence of the original
matrix. The generic polynomial projection hypothesis is an explicit equality
of literal polynomials; source consumers must discharge it by the actual
Fourier numerator calculation. No character equality, theta functional or
multiplicity assertion is supplied. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.FullDualUnipotentCoordinateR6
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3
open MultialphabetSupportProjectionR6 SupportedSingleAlphabetR6
open SingleAlphabetGreenNormalizationR6 MultialphabetSingleCoordinatesR6
open FinitePrimaryBasisIndicesR3 FiniteScalarFrobeniusOrbitsR3

section Coordinate
variable {O : Type*} [Fintype O] [DecidableEq O]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (w : O → ℕ) (n : ℕ) (hw : ∀ o, 0 < w o) (Q : ℚ) (hQ : Q ≠ 0)
  (o₀ : O) (ho₀ : w o₀ = 1)
  (v : MultialphabetSymmetricCoordinatesR3.space ℂ w n n)
  (P : FiniteHomogeneousSymmetricR3.space ℂ n n)
  (hproj : keepVariables ℂ n {o₀} v.val = MvPolynomial.rename (fun j => (o₀,j)) P.val)
  (i : Index w n) (hi : supportedPattern w n {o₀} i.1)

include hs hproj in
theorem normalized_coordinate :
    (FiniteGreenCoefficientExtensionR3.characteristicBasis h hb w n hw Q hQ ℂ).repr v i =
      algebraMap ℚ ℂ (Q ^ FiniteGreenAlphabetR3.partitionStatistic
        (selectedPartition w n n i o₀ ho₀ hi).val) *
      SpecializedHallLittlewoodBasisR3.coefficients h hb
        ((algebraMap ℚ ℂ).comp (SpecializedHallLittlewoodBasisR3.parameterEvaluation Q⁻¹)) P
        ((allEquiv n n le_rfl).symm (selectedPartition w n n i o₀ ho₀ hi)) := by
  let e := selected_degree w n n i o₀ ho₀ hi
  let p₀ := castSpace n e.symm P
  let f : O → HallLittlewoodFractionR3.Coeff →+* ℂ := fun o =>
    (algebraMap ℚ ℂ).comp (SpecializedHallLittlewoodBasisR3.parameterEvaluation (Q ^ w o)⁻¹)
  have he : keepVector ℂ w n n {o₀} v = singleVector h hb ℂ f w n n i o₀ p₀ hs hi := by
    apply Subtype.ext
    rw [keepVector_val ℂ w n n hw]
    change keepVariables ℂ n {o₀} v.val = MvPolynomial.rename (fun j => (o₀,j)) p₀.val
    rw [show p₀.val = P.val from castSpace_val n e.symm P]
    exact hproj
  have hk := normalized_coeff_keep ℂ w n n h hb (algebraMap ℚ ℂ) hw Q hQ {o₀} v i
  rw [if_pos hi, he] at hk
  change (MultialphabetNormalizedBaseChangeR3.normalizedBasis h hb
    (algebraMap ℚ ℂ) w n n hw Q hQ).repr v i = _
  rw [← hk, normalized_single_coordinate h hb ℂ w n n hw i o₀ p₀ hs hi
    (algebraMap ℚ ℂ) Q hQ]
  have hstat : CharacteristicBasisNormalizationR3.weightedStatistic w
      (MultialphabetNormalizedBaseChangeR3.labels w n n i) =
      FiniteGreenAlphabetR3.partitionStatistic (selectedPartition w n n i o₀ ho₀ hi).val :=
    SingleAlphabetGreenNormalizationR6.weightedStatistic_single w n i o₀ ho₀ hi
  rw [hstat]
  congr 1
  change SpecializedHallLittlewoodBasisR3.coefficients h hb
    ((algebraMap ℚ ℂ).comp (SpecializedHallLittlewoodBasisR3.parameterEvaluation (Q ^ w o₀)⁻¹))
    (castSpace n e.symm P) (i.2 o₀) = _
  rw [ho₀, pow_one, coefficients_cast, selectedShape_eq w n n i o₀ ho₀ hi le_rfl]

end Coordinate

section Linear
open FiniteMatrixPrimaryOrbitsR3 FiniteTorusDualLabelsR3
open FiniteDualSchurPolynomialsR3 FiniteGreenMatrixValuesR3
open TorusFourierSupportProjectionR6 UnipotentGreenSingleAlphabetR6
open UnipotentGreenSchurValuesR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  {I : Type} [Fintype I] [DecidableEq I] (hn : 1 ≤ Fintype.card I)
  (lam : LinearLabels F L (Fintype.card I))
  (P : FiniteHomogeneousSymmetricR3.space ℂ (Fintype.card I) (Fintype.card I))

local instance : DecidableEq (LinearOrbits F L (Fintype.card I)) := Classical.decEq _

include hs in
theorem linearValue_of_projection
    (hproj : keepVariables ℂ (Fintype.card I)
      {fixedAlphabet (scalarFrobenius F L) (Fintype.card I) hn 1}
      (linearVector F L (Fintype.card I) lam).val =
      MvPolynomial.rename (fun j =>
        (fixedAlphabet (scalarFrobenius F L) (Fintype.card I) hn 1,j)) P.val)
    (g : (Matrix I I F)ˣ) (hu : IsNilpotent (g.val - 1)) :
    FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan lam g =
      algebraMap ℚ ℂ ((Nat.card F : ℚ) ^ FiniteGreenAlphabetR3.partitionStatistic
        (linearPartition F L hJordan hn g hu).val) *
      SpecializedHallLittlewoodBasisR3.coefficients h hb
        ((algebraMap ℚ ℂ).comp
          (SpecializedHallLittlewoodBasisR3.parameterEvaluation (Nat.card F : ℚ)⁻¹)) P
        ((allEquiv (Fintype.card I) (Fintype.card I) le_rfl).symm
          (linearPartition F L hJordan hn g hu)) :=
  normalized_coordinate h hb hs (linearDegree F L) (Fintype.card I)
    (fun o => (linearDegree_bounds F L o).1) (Nat.card F) (fieldCard_ne_zero F)
    (fixedAlphabet (scalarFrobenius F L) (Fintype.card I) hn 1)
    (degree_fixedAlphabet (scalarFrobenius F L) (Fintype.card I) hn 1)
    (linearVector F L (Fintype.card I) lam) P hproj (linearIndex F L hJordan g)
    (linearIndex_supported F L hJordan hn g hu)

end Linear
end Feit.FullDualUnipotentCoordinateR6
