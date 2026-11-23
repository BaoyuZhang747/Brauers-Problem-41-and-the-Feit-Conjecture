import Feit.SourceUnequalLinearThetaFunctionalR6
import Feit.HeisenbergProjectorNormalizationR4

/-! The original unequal U1 Heisenberg character is transported to the exact
canonical SL subgroup used by the source selection theorems. Its actual
rho restriction pairing, multiplied by the proved Heisenberg degree, is
the constructed coefficient functional. Neither pairing nor degree is
replaced by a desired multiplicity. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUnequalLinearEtaFunctionalR6
open CenteredUnipotentHeisenbergR2 OrdinaryUnequalLengthsR6
open OrdinaryUnequalSelectorCoordinatesR6 FiniteSourceTwoColourTorusR6

section Coordinates
variable (F : Type) [Field F] [Finite F] (k a b : ℕ) (hab : b<a)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def upperEquiv : upper F (lengths k a b) ≃* linearUpper F k a b hab :=
  (CenteredLinearEmbeddedPairR3.upperEquiv F (lengths k a b)).trans
    (OrdinarySelectorCoordinateTransportR6.upperEquiv (linearEquiv F k a b hab)
      (SourceLinearStaircaseIsotypicR3.upper F (lengths k a b)))

theorem eta_original (u : upper F (lengths k a b)) :
    linearEta F k a b hab p (upperEquiv F k a b hab u) = eta F (lengths k a b) p u := by
  change OrdinarySelectorCoordinateTransportR6.eta (linearEquiv F k a b hab) _ _
    (OrdinarySelectorCoordinateTransportR6.upperEquiv (linearEquiv F k a b hab) _
      (CenteredLinearEmbeddedPairR3.upperEquiv F (lengths k a b) u)) = _
  rw [OrdinarySelectorCoordinateTransportR6.eta_original]
  exact CenteredLinearEmbeddedPairR3.embeddedEta_original F (lengths k a b) p u

omit [Finite F] in
theorem inclusion_square (u : upper F (lengths k a b)) :
    Matrix.SpecialLinearGroup.toGL (upperEquiv F k a b hab u).val =
      StandardLinearInductionR3.inclusion F (lengths k a b) (rank k a b)
        (sum_lengths_rank k a b hab.le) u := by
  change Matrix.SpecialLinearGroup.toGL
    (StandardLinearCharacterCoordinatesR3.specialEquiv F (lengths k a b)
      (rank k a b) (sum_lengths_rank k a b hab.le)
      (CenteredLinearEmbeddedPairR3.inclusion F (lengths k a b) u)) = _
  rw [StandardLinearCharacterCoordinatesR3.toGL_specialEquiv,
    StandardLinearRestrictionPairingR3.specialInclusion_upper]

theorem restriction_pairing (f : StandardLinearInductionR3.generalLinear F (rank k a b) → ℂ) :
    characterInnerProduct (eta F (lengths k a b) p : _ → ℂ)
      (fun u => f (StandardLinearInductionR3.inclusion F (lengths k a b)
        (rank k a b) (sum_lengths_rank k a b hab.le) u)) =
      characterInnerProduct (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
        (f ∘ Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a b hab).subtype) := by
  have he := VirtualFiberProduct.pairing_comp_equiv (upperEquiv F k a b hab)
    (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
    (f ∘ Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a b hab).subtype)
  change characterInnerProduct (fun u => linearEta F k a b hab p (upperEquiv F k a b hab u))
    (fun u => f (Matrix.SpecialLinearGroup.toGL (upperEquiv F k a b hab u).val)) = _ at he
  simpa only [eta_original, inclusion_square] using he

local instance : Fintype (normal F (lengths k a b)) := Fintype.ofFinite _

theorem theta_average_pairing (f : StandardLinearInductionR3.generalLinear F (rank k a b) → ℂ) :
    (Nat.card (normal F (lengths k a b)) : ℂ)⁻¹ *
      ∑ u : normal F (lengths k a b), (theta F (lengths k a b) p u⁻¹ : ℂ) *
        f (StandardLinearInductionR3.inclusion F (lengths k a b) (rank k a b)
          (sum_lengths_rank k a b hab.le) u.val) =
      ((eta F (lengths k a b) p).degree : ℂ) *
        characterInnerProduct (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
          (f ∘ Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a b hab).subtype) := by
  rw [← restriction_pairing F k a b hab p f]
  exact HeisenbergProjectorNormalizationR4.theta_average_eq_degree_mul_pairing
    (normal F (lengths k a b)) (theta F (lengths k a b) p)
    (theta_invariant F (lengths k a b) p) (commutator_mem_normal F (lengths k a b))
    (theta_radical F (lengths k a b) p)
    (fun u => f (StandardLinearInductionR3.inclusion F (lengths k a b) (rank k a b)
      (sum_lengths_rank k a b hab.le) u))

end Coordinates

section Source
open OrdinaryUniformRootCosetR6 SourcePacketTwoColourR6
open FiniteMatrixPrimaryOrbitsR3 SourcePacketCriterionR6
open SourceUnequalLinearThetaFunctionalR6 CenteredThetaCoefficientFunctionalR6
open SupportedSingleAlphabetR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hbpos : 0 < b) (hab : b<a) (hstable : Stable (scalarFrobenius F L) k lam)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)

local notation "rho" => linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbpos) p ψ
  (linearScalarLabel F L p ψ k h2kp lam a b ha hbpos hstable)

include hs hdual in
theorem original_rho_eta_functional :
    ((eta F (lengths k a b) p).degree : ℂ) *
      characterInnerProduct (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
        ((rho : _ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a b hab).subtype) =
      linearThetaFunctional F (lengths k a b) L hJordan
        (by rw [sum_lengths_rank k a b hab.le]; exact rank_pos ha hbpos) p h hb (rank k a b)
        (le_of_eq (sum_lengths_rank k a b hab.le))
        (castSpace (rank k a b) (sum_lengths_rank k a b hab.le).symm
          (localVector F L p ψ k h2kp lam a b ha hbpos hstable)) := by
  rw [← theta_average_pairing F k a b hab p (rho : _ → ℂ)]
  exact original_rho_theta_average F L p ψ k h2kp lam a b ha hbpos hstable hab h hb hs hdual hJordan hGL

end Source
end Feit.SourceUnequalLinearEtaFunctionalR6
