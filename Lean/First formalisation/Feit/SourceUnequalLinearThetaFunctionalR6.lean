import Feit.FullDualLinearThetaAverageR6
import Feit.FiniteSignedProductVectorR6
import Feit.SourceUnequalIdentityProjectionR6
import Feit.SourceUnequalActualAdamsR6
import Feit.OrdinaryUnequalSelectorCoordinatesR6
import Feit.SourcePacketCriterionR6

/-! The original same-psi unequal GL character on the actual centered normal
U2 is evaluated by the genuine singleton-alphabet theta functional. The
local signed product uses every original nonempty dual label, with its
actual degree and identity projection proved. No value or multiplicity
is supplied as a premise. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnequalLinearThetaFunctionalR6
open FiniteDualSupportAdamsR6 FiniteTorusDualLabelsR3
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open FiniteMatrixPrimaryOrbitsR3 ActualSourceScalarLabelsR5
open FiniteSignedProductVectorR6 FiniteDualSchurPolynomialsR3
open TorusFourierSupportProjectionR6 MultialphabetSupportProjectionR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0<a) (hbpos : 0<b)
  (hstable : Stable (scalarFrobenius F L) k lam)

local notation "label" => SourceUnequalActualAdamsR6.linearLabel F L p ψ k h2kp lam a b ha hbpos hstable
local notation "weight" => supportDegree (scalarFrobenius F L) (commonLevel (rank k a b)) (rank k a b) label
local notation "mu" => (fun o : Support (scalarFrobenius F L) (commonLevel (rank k a b)) (rank k a b) label => Subtype.val label (Subtype.val o))

omit [IsAlgClosed L] in
theorem support_card_le_rank (o : Support (scalarFrobenius F L)
    (commonLevel (rank k a b)) (rank k a b) label) :
    ((label).val o.val).card ≤ rank k a b :=
  label_card_le _ _ _ _ label o.val

omit [IsAlgClosed L] in
theorem support_weighted_card :
    (∑ o : Support (scalarFrobenius F L) (commonLevel (rank k a b)) (rank k a b) label,
      weight o * ((label).val o.val).card) = rank k a b := by
  have he := SourceUnequalDualSupportR6.support_value_sum F L p ψ (scalarFrobenius F L)
    (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    k h2kp lam hstable a b ha hbpos YoungDiagram.card rfl
  change (∑ o : Support (scalarFrobenius F L) (commonLevel (rank k a b)) (rank k a b) label,
    weight o * ((label).val o.val).card) =
      k*(StaircaseYoungDiagramsR2.staircase a).card+k*(StaircaseYoungDiagramsR2.staircase b).card at he
  change _=k*((StaircaseYoungDiagramsR2.staircase a).card+(StaircaseYoungDiagramsR2.staircase b).card)
  rw [Nat.mul_add]
  exact he

def localVector : FiniteHomogeneousSymmetricR3.space ℂ (rank k a b) (rank k a b) :=
  castVector ℂ (rank k a b) weight mu
    (support_card_le_rank F L p ψ k h2kp lam a b ha hbpos hstable) (rank k a b)
    (support_weighted_card F L p ψ k h2kp lam a b ha hbpos hstable)

theorem localVector_projection
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput) :
    keepVariables ℂ (rank k a b)
      {fixedAlphabet (scalarFrobenius F L) (rank k a b) (rank_pos ha hbpos) 1}
      (linearVector F L (rank k a b) label).val =
      MvPolynomial.rename (fun j =>
        (fixedAlphabet (scalarFrobenius F L) (rank k a b) (rank_pos ha hbpos) 1,j))
        (localVector F L p ψ k h2kp lam a b ha hbpos hstable).val := by
  change keepVariables ℂ (rank k a b)
      {fixedAlphabet (scalarFrobenius F L) (rank k a b) (rank_pos ha hbpos) 1}
      (linearExpression F L (rank k a b) label) = _
  refine (SourceUnequalIdentityProjectionR6.linear_identity_projection
    F L p ψ k h2kp lam a b ha hbpos hstable).trans ?_
  change _ = MvPolynomial.rename _
    (castVector ℂ (rank k a b) weight mu
      (support_card_le_rank F L p ψ k h2kp lam a b ha hbpos hstable) (rank k a b)
      (support_weighted_card F L p ψ k h2kp lam a b ha hbpos hstable)).val
  rw [castVector_val ℂ (rank k a b) weight mu
    (support_card_le_rank F L p ψ k h2kp lam a b ha hbpos hstable) (rank k a b)
    (support_weighted_card F L p ψ k h2kp lam a b ha hbpos hstable) hdual
    (fun o => (degree_bounds _ _ _ _ o.val).1),
    SourceUnequalIdentityProjectionR6.rename_label_product L (scalarFrobenius F L)
      (commonLevel (rank k a b)) (rank k a b) (rank_pos ha hbpos) label mu]
  rfl

section ActualAverage
open CenteredUnipotentHeisenbergR2 OrdinaryUnequalLengthsR6
open CenteredThetaCoefficientFunctionalR6 SupportedSingleAlphabetR6 SourcePacketCriterionR6

variable (hab : b<a) [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)

local instance : Fintype (normal F (lengths k a b)) := Fintype.ofFinite _

include hs hdual in
theorem original_rho_theta_average :
    (Nat.card (normal F (lengths k a b)) : ℂ)⁻¹ *
      ∑ u : normal F (lengths k a b),
        (theta F (lengths k a b) p u⁻¹ : ℂ) *
        linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbpos) p ψ
          (SourcePacketTwoColourR6.linearScalarLabel F L p ψ k h2kp lam a b ha hbpos hstable)
          (StandardLinearInductionR3.inclusion F (lengths k a b)
            (rank k a b) (sum_lengths_rank k a b hab.le) u.val) =
      linearThetaFunctional F (lengths k a b) L hJordan
        (by rw [sum_lengths_rank k a b hab.le]; exact rank_pos ha hbpos) p h hb (rank k a b)
        (le_of_eq (sum_lengths_rank k a b hab.le))
        (castSpace (rank k a b) (sum_lengths_rank k a b hab.le).symm
          (localVector F L p ψ k h2kp lam a b ha hbpos hstable)) := by
  exact FullDualLinearThetaAverageR6.theta_average_of_projection_rank
    h hb hs F L hJordan (lengths k a b) (rank k a b)
    (sum_lengths_rank k a b hab.le) (rank_pos ha hbpos) p hGL label
    (localVector F L p ψ k h2kp lam a b ha hbpos hstable)
    (localVector_projection F L p ψ k h2kp lam a b ha hbpos hstable hdual)

end ActualAverage
end Feit.SourceUnequalLinearThetaFunctionalR6
