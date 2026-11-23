import Feit.FullDualUnitaryThetaAverageR6
import Feit.FiniteSignedProductVectorR6
import Feit.SourceUnequalIdentityProjectionR6
import Feit.SourceUnequalActualAdamsR6
import Feit.OrdinaryUnequalSelectorCoordinatesR6
import Feit.SourcePacketCriterionR6

/-! The original same-psi unequal GU character on the actual centered U2
is evaluated by its genuine singleton-alphabet theta functional. The local
signed product is constructed from every actual nonempty dual label, with
its degree and projection proved. The global GU sign, original nested
two-colour label, full row-sum strings and same embedding e are retained.
No target coefficient, average or multiplicity is a premise. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnequalUnitaryThetaFunctionalR6
open FiniteDualSupportAdamsR6 FiniteTorusDualLabelsR3
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open FiniteUnitaryEigenKernelProfilesR3 ActualSourceScalarLabelsR5
open FiniteSignedProductVectorR6 FiniteDualSchurPolynomialsR3
open TorusFourierSupportProjectionR6 MultialphabetSupportProjectionR6
open StaircaseYoungDiagramsR2

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0<a) (hbpos : 0<b)
  (hstable : Stable (inverseFrobenius F L) k lam)

local notation "label" => SourceUnequalActualAdamsR6.unitaryLabel F L p ψ k h2kp lam a b ha hbpos hstable
local notation "weight" => supportDegree (inverseFrobenius F L) (commonLevel (rank k a b)) (rank k a b) label
local notation "mu" => (fun o : Support (inverseFrobenius F L) (commonLevel (rank k a b)) (rank k a b) label => Subtype.val label (Subtype.val o))
local notation "signExponent" => rank k a b/2 +
  (k*FiniteGreenAlphabetR3.partitionStatistic (staircase a)+k*FiniteGreenAlphabetR3.partitionStatistic (staircase b))

omit [IsAlgClosed L] in
theorem support_card_le_rank (o : Support (inverseFrobenius F L)
    (commonLevel (rank k a b)) (rank k a b) label) :
    ((label).val o.val).card ≤ rank k a b :=
  label_card_le _ _ _ _ label o.val

omit [IsAlgClosed L] in
theorem support_weighted_card :
    (∑ o : Support (inverseFrobenius F L) (commonLevel (rank k a b)) (rank k a b) label,
      weight o * ((label).val o.val).card) = rank k a b := by
  have he := SourceUnequalDualSupportR6.support_value_sum F L p ψ (inverseFrobenius F L)
    (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    k h2kp lam hstable a b ha hbpos YoungDiagram.card rfl
  change (∑ o : Support (inverseFrobenius F L) (commonLevel (rank k a b)) (rank k a b) label,
    weight o*((label).val o.val).card) = k*(staircase a).card+k*(staircase b).card at he
  change _=k*((staircase a).card+(staircase b).card)
  rw [Nat.mul_add]
  exact he

def localVector : FiniteHomogeneousSymmetricR3.space ℂ (rank k a b) (rank k a b) :=
  (-1:ℂ)^signExponent •
    castVector ℂ (rank k a b) weight mu
      (support_card_le_rank F L p ψ k h2kp lam a b ha hbpos hstable) (rank k a b)
      (support_weighted_card F L p ψ k h2kp lam a b ha hbpos hstable)

theorem localVector_projection
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput) :
    keepVariables ℂ (rank k a b)
      {fixedAlphabet (inverseFrobenius F L) (rank k a b) (rank_pos ha hbpos) 1}
      (unitaryVector F L (rank k a b) label).val =
      MvPolynomial.rename (fun j =>
        (fixedAlphabet (inverseFrobenius F L) (rank k a b) (rank_pos ha hbpos) 1,j))
        (localVector F L p ψ k h2kp lam a b ha hbpos hstable).val := by
  change keepVariables ℂ (rank k a b)
      {fixedAlphabet (inverseFrobenius F L) (rank k a b) (rank_pos ha hbpos) 1}
      (FiniteDualSchurPolynomialsR3.unitaryExpression F L (rank k a b) label) = _
  refine (SourceUnequalIdentityProjectionR6.unitary_identity_projection
    F L p ψ k h2kp lam a b ha hbpos hstable).trans ?_
  change _ = MvPolynomial.rename _ ((-1:ℂ)^signExponent •
    (castVector ℂ (rank k a b) weight mu
      (support_card_le_rank F L p ψ k h2kp lam a b ha hbpos hstable) (rank k a b)
      (support_weighted_card F L p ψ k h2kp lam a b ha hbpos hstable)).val)
  rw [castVector_val ℂ (rank k a b) weight mu
    (support_card_le_rank F L p ψ k h2kp lam a b ha hbpos hstable) (rank k a b)
    (support_weighted_card F L p ψ k h2kp lam a b ha hbpos hstable) hdual
    (fun o => (degree_bounds _ _ _ _ o.val).1), map_smul,
    SourceUnequalIdentityProjectionR6.rename_label_product L (inverseFrobenius F L)
      (commonLevel (rank k a b)) (rank k a b) (rank_pos ha hbpos) label mu]
  rfl

section ActualAverage
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3 OrdinaryUnequalLengthsR6
open CenteredThetaCoefficientFunctionalR6 SupportedSingleAlphabetR6 SourcePacketCriterionR6

variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hab : b<a) [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)

local instance : Fintype (normal F K hquad (lengths k a b)) := Fintype.ofFinite _

include hs hdual in
theorem original_rho_theta_average :
    (Nat.card (normal F K hquad (lengths k a b)) : ℂ)⁻¹ *
      ∑ u : normal F K hquad (lengths k a b),
        (theta F K hquad (lengths k a b) p u⁻¹ : ℂ) *
        unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbpos) p ψ
          (SourcePacketTwoColourR6.unitaryScalarLabel F L p ψ k h2kp lam a b ha hbpos hstable)
          (StandardUnitaryInductionR3.inclusion F K hquad (lengths k a b)
            (rank k a b) (sum_lengths_rank k a b hab.le) u.val) =
      unitaryThetaFunctional F K hquad (lengths k a b) L e hJordan
        (by rw [sum_lengths_rank k a b hab.le]; exact rank_pos ha hbpos) p h hb (rank k a b)
        (le_of_eq (sum_lengths_rank k a b hab.le))
        (castSpace (rank k a b) (sum_lengths_rank k a b hab.le).symm
          (localVector F L p ψ k h2kp lam a b ha hbpos hstable)) := by
  exact FullDualUnitaryThetaAverageR6.theta_average_of_projection_rank
    h hb hs F K L hquad e hJordan (lengths k a b) (rank k a b)
    (sum_lengths_rank k a b hab.le) (rank_pos ha hbpos) p hGU label
    (localVector F L p ψ k h2kp lam a b ha hbpos hstable)
    (localVector_projection F L p ψ k h2kp lam a b ha hbpos hstable hdual)

end ActualAverage
end Feit.SourceUnequalUnitaryThetaFunctionalR6
