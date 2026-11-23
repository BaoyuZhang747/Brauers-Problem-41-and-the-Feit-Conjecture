import Feit.SourceUniformLinearThetaFunctionalR6
import Feit.HeisenbergProjectorNormalizationR4

/-! The original U1 Heisenberg character is transported to the exact
canonical SL subgroup used by the source selection theorems. Its actual
rho restriction pairing, multiplied by the proved Heisenberg degree, is
the constructed coefficient functional. Neither pairing nor degree is
replaced by a desired multiplicity. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUniformLinearEtaFunctionalR6
open CenteredUnipotentHeisenbergR2 CenteredUnipotentCharacterValuesR2
open OrdinaryUniformSelectorCoordinatesR6 OrdinaryUniformTorusLabelR6

section Coordinates
variable (F : Type) [Field F] [Finite F] (k a : ℕ)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def upperEquiv : upper F (uniformLengths k a) ≃* linearUpper F k a :=
  (CenteredLinearEmbeddedPairR3.upperEquiv F (uniformLengths k a)).trans
    (OrdinarySelectorCoordinateTransportR6.upperEquiv (linearEquiv F k a)
      (SourceLinearStaircaseIsotypicR3.upper F (uniformLengths k a)))

theorem eta_original (u : upper F (uniformLengths k a)) :
    linearEta F k a p (upperEquiv F k a u) = eta F (uniformLengths k a) p u := by
  change OrdinarySelectorCoordinateTransportR6.eta (linearEquiv F k a) _ _
    (OrdinarySelectorCoordinateTransportR6.upperEquiv (linearEquiv F k a) _
      (CenteredLinearEmbeddedPairR3.upperEquiv F (uniformLengths k a) u)) = _
  rw [OrdinarySelectorCoordinateTransportR6.eta_original]
  exact CenteredLinearEmbeddedPairR3.embeddedEta_original F (uniformLengths k a) p u

omit [Finite F] in
theorem inclusion_square (u : upper F (uniformLengths k a)) :
    Matrix.SpecialLinearGroup.toGL (upperEquiv F k a u).val =
      StandardLinearInductionR3.inclusion F (uniformLengths k a) (rank k a)
        (sum_lengths_rank k a) u := by
  change Matrix.SpecialLinearGroup.toGL
    (StandardLinearCharacterCoordinatesR3.specialEquiv F (uniformLengths k a)
      (rank k a) (sum_lengths_rank k a)
      (CenteredLinearEmbeddedPairR3.inclusion F (uniformLengths k a) u)) = _
  rw [StandardLinearCharacterCoordinatesR3.toGL_specialEquiv,
    StandardLinearRestrictionPairingR3.specialInclusion_upper]

theorem restriction_pairing (f : StandardLinearInductionR3.generalLinear F (rank k a) → ℂ) :
    characterInnerProduct (eta F (uniformLengths k a) p : _ → ℂ)
      (fun u => f (StandardLinearInductionR3.inclusion F (uniformLengths k a)
        (rank k a) (sum_lengths_rank k a) u)) =
      characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
        (f ∘ Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a).subtype) := by
  have he := VirtualFiberProduct.pairing_comp_equiv (upperEquiv F k a)
    (linearEta F k a p : linearUpper F k a → ℂ)
    (f ∘ Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a).subtype)
  change characterInnerProduct (fun u => linearEta F k a p (upperEquiv F k a u))
    (fun u => f (Matrix.SpecialLinearGroup.toGL (upperEquiv F k a u).val)) = _ at he
  simpa only [eta_original, inclusion_square] using he

local instance : Fintype (normal F (uniformLengths k a)) := Fintype.ofFinite _

theorem theta_average_pairing (f : StandardLinearInductionR3.generalLinear F (rank k a) → ℂ) :
    (Nat.card (normal F (uniformLengths k a)) : ℂ)⁻¹ *
      ∑ u : normal F (uniformLengths k a), (theta F (uniformLengths k a) p u⁻¹ : ℂ) *
        f (StandardLinearInductionR3.inclusion F (uniformLengths k a) (rank k a)
          (sum_lengths_rank k a) u.val) =
      ((eta F (uniformLengths k a) p).degree : ℂ) *
        characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
          (f ∘ Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a).subtype) := by
  rw [← restriction_pairing F k a p f]
  exact HeisenbergProjectorNormalizationR4.theta_average_eq_degree_mul_pairing
    (normal F (uniformLengths k a)) (theta F (uniformLengths k a) p)
    (theta_invariant F (uniformLengths k a) p) (commutator_mem_normal F (uniformLengths k a))
    (theta_radical F (uniformLengths k a) p)
    (fun u => f (StandardLinearInductionR3.inclusion F (uniformLengths k a) (rank k a)
      (sum_lengths_rank k a) u))

end Coordinates

section Source
open OrdinaryUniformRootCosetR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 SourcePacketCriterionR6
open SourceUniformLinearThetaFunctionalR6 CenteredThetaCoefficientFunctionalR6
open SupportedSingleAlphabetR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (scalarFrobenius F L) k lam)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)

local notation "rho" => linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
  (linearScalarLabel F L p ψ k hkp lam a ha hstable)

include hs hdual in
theorem original_rho_eta_functional :
    ((eta F (uniformLengths k a) p).degree : ℂ) *
      characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
        ((rho : _ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a).subtype) =
      linearThetaFunctional F (uniformLengths k a) L hJordan
        (by rw [sum_lengths_rank]; exact rank_pos ha) p h hb (rank k a)
        (le_of_eq (sum_lengths_rank k a))
        (castSpace (rank k a) (sum_lengths_rank k a).symm
          (localVector F L p ψ k hkp lam a ha hstable)) := by
  rw [← theta_average_pairing F k a p (rho : _ → ℂ)]
  exact original_rho_theta_average F L p ψ k hkp lam a ha hstable h hb hs hdual hJordan hGL

end Source
end Feit.SourceUniformLinearEtaFunctionalR6
