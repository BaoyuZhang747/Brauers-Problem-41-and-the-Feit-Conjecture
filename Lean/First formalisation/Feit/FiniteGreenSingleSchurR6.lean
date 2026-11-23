import Feit.SupportedSingleAlphabetR6
import Feit.FiniteGreenSingleAlphabetR6
import Feit.FiniteDualJacobiTrudiInputR6
import Feit.UnipotentGreenSingleAlphabetR6

/-! The literal projected Green numerator is the renamed, usual-label
Schur polynomial. The universal integer dual Jacobi--Trudi proposition is
kept explicit. The actual support equation constructs the local homogeneous
vector and transports its coordinate to the same actual partition in the
standard finite alphabet; no polynomial or coefficient comparison is assumed.
The original global unitary sign and signed parameter Q are retained. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.FiniteGreenSingleSchurR6
open MvPolynomial FiniteGreenAlphabetR3 FiniteNewtonDeterminantR3
open FiniteGreenSingleAlphabetR6 FiniteGreenValueCoordinatesR3
open MultialphabetSupportProjectionR6 SupportedSingleAlphabetR6
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3

variable {O : Type*} [Fintype O] [DecidableEq O]
  (d : O → ℕ) (n : ℕ) (hd : ∀ o, 0 < d o) (o₀ : O) (ho₀ : d o₀ = 1)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)

include hdual in
theorem single_signedNewton (lam : YoungDiagram) :
    diagramExpression (fun r => (-1 : ℚ)^(r-1) • alphabetPower n o₀ r) lam.transpose =
      rename (fun j => (o₀,j)) (FiniteJacobiTrudiR3.schur (Fin n) ℚ lam) := by
  have he := congrArg (rename (fun j => (o₀,j)))
    (FiniteDualJacobiTrudiInputR6.signedNewton_transpose_eq_schur (Fin n) ℚ hdual lam)
  simpa only [map_diagramExpression, map_smul, psum, map_sum, map_pow,
    rename_X, alphabetPower] using he

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (i : FinitePrimaryBasisIndicesR3.Index d n)
  (hi : supportedPattern d n {o₀} i.1)

include hdual in
theorem linearOne_eq_single (Q : ℚ) (lam : PartitionOf n) :
    linearOneVector d n hd o₀ ho₀ lam =
      MultialphabetSingleCoordinatesR6.singleVector h hb ℚ
        (fun o => SpecializedHallLittlewoodBasisR3.parameterEvaluation (Q^d o)⁻¹)
        d n n i o₀ (localSchurVector d n n i o₀ ho₀ hi le_rfl lam) hs hi := by
  apply Subtype.ext
  change diagramExpression (fun r => (-1 : ℚ)^(r-1) • alphabetPower n o₀ r)
    lam.val.transpose = rename (fun j => (o₀,j))
      (localSchurVector d n n i o₀ ho₀ hi le_rfl lam).val
  rw [localSchurVector_val]
  exact single_signedNewton n o₀ hdual lam.val

include hdual hs in
theorem linearOne_coordinate (Q : ℚ) (hQ : Q ≠ 0) (lam : PartitionOf n) :
    (characteristicBasis h hb d n hd Q hQ).repr
      (linearOneVector d n hd o₀ ho₀ lam) i =
      Q ^ CharacteristicBasisNormalizationR3.weightedStatistic d
        (FinitePrimaryBasisIndicesR3.labels d n i) *
      SpecializedHallLittlewoodBasisR3.coefficients h hb
        (SpecializedHallLittlewoodBasisR3.parameterEvaluation Q⁻¹)
        (FiniteSchurHomogeneityR3.schurVector ℚ n n
          ((partitionEquiv n).symm lam))
        ((partitionEquiv n).symm (selectedPartition d n n i o₀ ho₀ hi)) := by
  rw [characteristicBasis, CharacteristicBasisNormalizationR3.normalizedBasis_repr]
  congr 1
  change (MultialphabetHallLittlewoodBasisR3.basis h hb ℚ
    (fun o => SpecializedHallLittlewoodBasisR3.parameterEvaluation (Q^d o)⁻¹)
      d n n hd).repr (linearOneVector d n hd o₀ ho₀ lam) i = _
  rw [linearOne_eq_single d n hd o₀ ho₀ hdual h hb hs i hi Q lam,
    MultialphabetSingleCoordinatesR6.single_coordinate]
  change SpecializedHallLittlewoodBasisR3.coefficients h hb
    (SpecializedHallLittlewoodBasisR3.parameterEvaluation (Q^d o₀)⁻¹)
    (localSchurVector d n n i o₀ ho₀ hi le_rfl lam) (i.2 o₀) = _
  rw [ho₀, pow_one]
  exact localSchurVector_coefficient d n n i o₀ ho₀ hi h hb _ le_rfl lam

include hdual hs in
theorem linearCoordinate_supported (Q : ℚ) (hQ : Q ≠ 0) (lam : PartitionOf n) :
    linearCoordinate h hb d n hd Q hQ lam i =
      Q ^ CharacteristicBasisNormalizationR3.weightedStatistic d
        (FinitePrimaryBasisIndicesR3.labels d n i) *
      SpecializedHallLittlewoodBasisR3.coefficients h hb
        (SpecializedHallLittlewoodBasisR3.parameterEvaluation Q⁻¹)
        (FiniteSchurHomogeneityR3.schurVector ℚ n n
          ((partitionEquiv n).symm lam))
        ((partitionEquiv n).symm (selectedPartition d n n i o₀ ho₀ hi)) := by
  rw [← linearOne_coordinate d n hd o₀ ho₀ hdual h hb hs i hi Q hQ lam,
    linearOneVector_eq_keep]
  exact (UnipotentGreenSingleAlphabetR6.coordinate_keep h hb d n hd Q hQ
    {o₀} _ i hi).symm

include hdual hs in
theorem unitaryCoordinate_supported (Q : ℚ) (hQ : Q ≠ 0) (lam : PartitionOf n) :
    unitaryCoordinate h hb d n hd Q hQ lam i =
      (-1 : ℚ)^(n/2 + partitionStatistic lam.val.transpose) *
      (Q ^ CharacteristicBasisNormalizationR3.weightedStatistic d
        (FinitePrimaryBasisIndicesR3.labels d n i) *
      SpecializedHallLittlewoodBasisR3.coefficients h hb
        (SpecializedHallLittlewoodBasisR3.parameterEvaluation Q⁻¹)
        (FiniteSchurHomogeneityR3.schurVector ℚ n n
          ((partitionEquiv n).symm lam))
        ((partitionEquiv n).symm (selectedPartition d n n i o₀ ho₀ hi))) := by
  rw [unitaryCoordinate_eq_signed,
    linearCoordinate_supported d n hd o₀ ho₀ hdual h hb hs i hi Q hQ lam]

end Feit.FiniteGreenSingleSchurR6
