import Feit.SourceUnequalUnitaryThetaFunctionalR6
import Feit.HeisenbergProjectorNormalizationR4

/-! The original unequal unitary Heisenberg character is transported through
the same signed Hermitian isometry to the canonical SU upper subgroup.
The actual rho restriction pairing, multiplied by the positive Heisenberg
degree, equals the constructed singleton coefficient functional. The
inclusion square and eta transport are proved, not supplied. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnequalUnitaryEtaFunctionalR6
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3 OrdinaryUnequalLengthsR6
open OrdinaryUnequalSelectorCoordinatesR6 FiniteSourceTwoColourTorusR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

section Coordinates
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (k a b : ℕ) (hab : b<a)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

local instance (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def upperEquiv : upper F K hquad (lengths k a b) ≃* unitaryUpper F K hquad k a b hab :=
  (CenteredStandardSpecialUnitaryR3.upperEquiv F K hquad (lengths k a b)).trans
    (OrdinarySelectorCoordinateTransportR6.upperEquiv (unitaryEquiv F K hquad k a b hab)
      (StandardUnitaryStaircaseIsotypicR3.upper F K hquad (lengths k a b)))

theorem eta_original (u : upper F K hquad (lengths k a b)) :
    unitaryEta F K hquad k a b hab p (upperEquiv F K hquad k a b hab u) =
      eta F K hquad (lengths k a b) p u := by
  change OrdinarySelectorCoordinateTransportR6.eta (unitaryEquiv F K hquad k a b hab) _ _
    (OrdinarySelectorCoordinateTransportR6.upperEquiv (unitaryEquiv F K hquad k a b hab) _
      (CenteredStandardSpecialUnitaryR3.upperEquiv F K hquad (lengths k a b) u)) = _
  rw [OrdinarySelectorCoordinateTransportR6.eta_original]
  exact CenteredStandardSpecialUnitaryR3.upperEta_original F K hquad (lengths k a b) p u

private theorem cast_toGU {n m : ℕ} (heq : n=m) (g : standardSU F K hquad n) :
    toGU F K hquad m ((show standardSU F K hquad n ≃* standardSU F K hquad m by rw [heq]) g) =
      HermitianIsometryGroupEquivR3.standardReindexEquiv (finCongr heq)
        (QuadraticFiniteFieldTraceOneR2.sigma F K hquad).toRingEquiv (toGU F K hquad n g) := by
  subst m
  apply Subtype.ext
  apply Units.ext
  ext i j
  rfl

theorem inclusion_square (u : upper F K hquad (lengths k a b)) :
    toGU F K hquad (rank k a b) (upperEquiv F K hquad k a b hab u).val =
      StandardUnitaryInductionR3.inclusion F K hquad (lengths k a b) (rank k a b)
        (sum_lengths_rank k a b hab.le) u := by
  change toGU F K hquad (rank k a b)
    ((show standardSU F K hquad (∑ s, lengths k a b s) ≃*
      standardSU F K hquad (rank k a b) by rw [sum_lengths_rank k a b hab.le])
      (upperInclusion F K hquad (lengths k a b) u)) = _
  exact cast_toGU F K hquad (sum_lengths_rank k a b hab.le)
    (upperInclusion F K hquad (lengths k a b) u)

theorem restriction_pairing (f : standardGU F K hquad (rank k a b) → ℂ) :
    characterInnerProduct (eta F K hquad (lengths k a b) p : _ → ℂ)
      (fun u => f (StandardUnitaryInductionR3.inclusion F K hquad (lengths k a b)
        (rank k a b) (sum_lengths_rank k a b hab.le) u)) =
      characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
        (f ∘ toGU F K hquad (rank k a b) ∘ (unitaryUpper F K hquad k a b hab).subtype) := by
  have he := VirtualFiberProduct.pairing_comp_equiv (upperEquiv F K hquad k a b hab)
    (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
    (f ∘ toGU F K hquad (rank k a b) ∘ (unitaryUpper F K hquad k a b hab).subtype)
  change characterInnerProduct (fun u => unitaryEta F K hquad k a b hab p
    (upperEquiv F K hquad k a b hab u))
    (fun u => f (toGU F K hquad (rank k a b) (upperEquiv F K hquad k a b hab u).val)) = _ at he
  simpa only [eta_original, inclusion_square] using he

local instance : Fintype (normal F K hquad (lengths k a b)) := Fintype.ofFinite _

theorem theta_average_pairing (f : standardGU F K hquad (rank k a b) → ℂ) :
    (Nat.card (normal F K hquad (lengths k a b)) : ℂ)⁻¹ *
      ∑ u : normal F K hquad (lengths k a b),
        (theta F K hquad (lengths k a b) p u⁻¹ : ℂ) *
        f (StandardUnitaryInductionR3.inclusion F K hquad (lengths k a b) (rank k a b)
          (sum_lengths_rank k a b hab.le) u.val) =
      ((eta F K hquad (lengths k a b) p).degree : ℂ) *
        characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
          (f ∘ toGU F K hquad (rank k a b) ∘ (unitaryUpper F K hquad k a b hab).subtype) := by
  rw [← restriction_pairing F K hquad k a b hab p f]
  exact HeisenbergProjectorNormalizationR4.theta_average_eq_degree_mul_pairing
    (normal F K hquad (lengths k a b)) (theta F K hquad (lengths k a b) p)
    (theta_invariant F K hquad (lengths k a b) p) (commutator_mem_normal F K hquad (lengths k a b))
    (theta_radical F K hquad (lengths k a b) p)
    (fun u => f (StandardUnitaryInductionR3.inclusion F K hquad (lengths k a b) (rank k a b)
      (sum_lengths_rank k a b hab.le) u))

end Coordinates

section Source
open OrdinaryUniformRootCosetR6 SourcePacketTwoColourR6
open FiniteUnitaryEigenKernelProfilesR3 SourcePacketCriterionR6
open SourceUnequalUnitaryThetaFunctionalR6 CenteredThetaCoefficientFunctionalR6
open SupportedSingleAlphabetR6

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)

local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local notation "rho" => unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbpos) p ψ
  (unitaryScalarLabel F L p ψ k h2kp lam a b ha hbpos hstable)

include hs hdual in
theorem original_rho_eta_functional :
    ((eta F K hquad (lengths k a b) p).degree : ℂ) *
      characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
        ((rho : _ → ℂ) ∘ toGU F K hquad (rank k a b) ∘ (unitaryUpper F K hquad k a b hab).subtype) =
      unitaryThetaFunctional F K hquad (lengths k a b) L e hJordan
        (by rw [sum_lengths_rank k a b hab.le]; exact rank_pos ha hbpos) p h hb (rank k a b)
        (le_of_eq (sum_lengths_rank k a b hab.le))
        (castSpace (rank k a b) (sum_lengths_rank k a b hab.le).symm
          (localVector F L p ψ k h2kp lam a b ha hbpos hstable)) := by
  rw [← theta_average_pairing F K hquad k a b hab p (rho : _ → ℂ)]
  exact original_rho_theta_average F L p ψ k h2kp lam a b ha hbpos hstable
    K hquad e hab h hb hs hdual hJordan hGU

end Source
end Feit.SourceUnequalUnitaryEtaFunctionalR6
