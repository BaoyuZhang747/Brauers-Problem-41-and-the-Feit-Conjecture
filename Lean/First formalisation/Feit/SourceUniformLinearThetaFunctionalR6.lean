import Feit.FullDualLinearThetaAverageR6
import Feit.FiniteSignedProductVectorR6
import Feit.SourceUniformIdentityProjectionR6
import Feit.OrdinaryUniformSelectorCoordinatesR6
import Feit.SourcePacketCriterionR6

/-! The original same-psi uniform GL character on its actual centered normal
U2 is evaluated by the genuine singleton-alphabet theta functional. The
literal local signed product is constructed, its degree and projection are
proved, and the original full-dual character formula supplies the values.
No character equality, polynomial equality, average or multiplicity-one
assertion is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUniformLinearThetaFunctionalR6
open FiniteDualSupportAdamsR6 FiniteTorusDualLabelsR3
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 StaircaseYoungDiagramsR2
open SourceUniformDualSupportR6 FiniteSignedProductVectorR6
open FiniteDualSchurPolynomialsR3 TorusFourierSupportProjectionR6
open MultialphabetSupportProjectionR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (scalarFrobenius F L) k lam)

local notation "label" => linearDualLabel F L p ψ k hkp lam a ha hstable
local notation "weight" => supportDegree (scalarFrobenius F L) (commonLevel (rank k a)) (rank k a) label

theorem staircase_card_le_rank : (staircase a).card ≤ rank k a := by
  change (staircase a).card ≤ k * (staircase a).card
  simpa only [one_mul] using Nat.mul_le_mul_right (staircase a).card
    (show 1 ≤ k from NeZero.pos k)

omit [IsAlgClosed L] in
theorem support_weighted_card :
    (∑ o : Support (scalarFrobenius F L) (commonLevel (rank k a)) (rank k a) label,
      weight o * (staircase a).card) = rank k a := by
  rw [← Finset.sum_mul, linear_support_degree F L p ψ k hkp lam a ha hstable]
  rfl

def localVector : FiniteHomogeneousSymmetricR3.space ℂ (rank k a) (rank k a) :=
  castVector ℂ (rank k a) weight (fun _ => staircase a)
    (fun _ => staircase_card_le_rank k a) (rank k a)
    (support_weighted_card F L p ψ k hkp lam a ha hstable)

theorem localVector_projection
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput) :
    keepVariables ℂ (rank k a)
      {fixedAlphabet (scalarFrobenius F L) (rank k a) (rank_pos ha) 1}
      (linearVector F L (rank k a) label).val =
      MvPolynomial.rename (fun j =>
        (fixedAlphabet (scalarFrobenius F L) (rank k a) (rank_pos ha) 1,j))
        (localVector F L p ψ k hkp lam a ha hstable).val := by
  change keepVariables ℂ (rank k a)
      {fixedAlphabet (scalarFrobenius F L) (rank k a) (rank_pos ha) 1}
      (linearExpression F L (rank k a) label) = _
  rw [SourceUniformIdentityProjectionR6.linear_identity_projection
    F L p ψ k hkp lam a ha hstable]
  change _ = MvPolynomial.rename _
    (castVector ℂ (rank k a) weight (fun _ => staircase a)
      (fun _ => staircase_card_le_rank k a) (rank k a)
      (support_weighted_card F L p ψ k hkp lam a ha hstable)).val
  rw [castVector_val ℂ (rank k a) weight (fun _ => staircase a)
    (fun _ => staircase_card_le_rank k a) (rank k a)
    (support_weighted_card F L p ψ k hkp lam a ha hstable) hdual
    (fun o => (FiniteTorusDualLabelsR3.degree_bounds _ _ _ _ o.val).1),
    SourceUniformIdentityProjectionR6.rename_identity_product L (scalarFrobenius F L)
      (commonLevel (rank k a)) (rank k a) (rank_pos ha) label a]

section ActualAverage
open CenteredUnipotentHeisenbergR2 CenteredUnipotentCharacterValuesR2
open OrdinaryUniformSelectorCoordinatesR6 CenteredThetaCoefficientFunctionalR6
open SupportedSingleAlphabetR6 SourcePacketCriterionR6

variable [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)

local instance : Fintype (normal F (uniformLengths k a)) := Fintype.ofFinite _

include hs hdual in
theorem original_rho_theta_average :
    (Nat.card (normal F (uniformLengths k a)) : ℂ)⁻¹ *
      ∑ u : normal F (uniformLengths k a),
        (theta F (uniformLengths k a) p u⁻¹ : ℂ) *
        linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
          (linearScalarLabel F L p ψ k hkp lam a ha hstable)
          (StandardLinearInductionR3.inclusion F (uniformLengths k a)
            (rank k a) (sum_lengths_rank k a) u.val) =
      linearThetaFunctional F (uniformLengths k a) L hJordan
        (by rw [sum_lengths_rank]; exact rank_pos ha) p h hb (rank k a)
        (le_of_eq (sum_lengths_rank k a))
        (castSpace (rank k a) (sum_lengths_rank k a).symm
          (localVector F L p ψ k hkp lam a ha hstable)) := by
  exact FullDualLinearThetaAverageR6.theta_average_of_projection_rank
    h hb hs F L hJordan (uniformLengths k a) (rank k a)
    (sum_lengths_rank k a) (rank_pos ha) p hGL label
    (localVector F L p ψ k hkp lam a ha hstable)
    (localVector_projection F L p ψ k hkp lam a ha hstable hdual)

end ActualAverage
end Feit.SourceUniformLinearThetaFunctionalR6
