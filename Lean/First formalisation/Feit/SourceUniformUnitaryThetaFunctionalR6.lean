import Feit.FullDualUnitaryThetaAverageR6
import Feit.FiniteSignedProductVectorR6
import Feit.SourceUniformIdentityProjectionR6
import Feit.OrdinaryUniformSelectorCoordinatesR6
import Feit.SourcePacketCriterionR6
import Feit.OrdinaryUniformAmbientCoordinatesR6

/-! The actual original uniform full-dual GU character on the actual centered
normal U2 has the genuine singleton-alphabet theta functional as its average.
The local polynomial is CONSTRUCTED from the original fixed-psi dual support;
its degree, homogeneous symmetry and identity-alphabet projection are proved.
Both the local Fourier signs and the global positive-character GU sign are
retained. No target average, functional identity or total multiplicity-one
premise is supplied. The same e and actual standard inclusion/isometry are
used throughout. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUniformUnitaryThetaFunctionalR6
open FiniteDualSupportAdamsR6 FiniteTorusDualLabelsR3
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open FiniteUnitaryEigenKernelProfilesR3 StaircaseYoungDiagramsR2
open SourceUniformDualSupportR6 FiniteSignedProductVectorR6
open FiniteDualSchurPolynomialsR3 TorusFourierSupportProjectionR6
open MultialphabetSupportProjectionR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (inverseFrobenius F L) k lam)

local notation "label" => unitaryDualLabel F L p ψ k hkp lam a ha hstable
local notation "weight" => supportDegree (inverseFrobenius F L) (commonLevel (rank k a)) (rank k a) label

theorem staircase_card_le_rank : (staircase a).card ≤ rank k a := by
  change (staircase a).card ≤ k * (staircase a).card
  simpa only [one_mul] using Nat.mul_le_mul_right (staircase a).card
    (show 1 ≤ k from NeZero.pos k)

omit [IsAlgClosed L] in
theorem support_weighted_card :
    (∑ o : Support (inverseFrobenius F L) (commonLevel (rank k a)) (rank k a) label,
      weight o * (staircase a).card) = rank k a := by
  rw [← Finset.sum_mul, unitary_support_degree F L p ψ k hkp lam a ha hstable]
  rfl

/-- Literal local signed product, including the original GU global sign. -/
def localVector : FiniteHomogeneousSymmetricR3.space ℂ (rank k a) (rank k a) :=
  (-1 : ℂ)^((rank k a)/2 + k * FiniteGreenAlphabetR3.partitionStatistic (staircase a)) •
    castVector ℂ (rank k a) weight (fun _ => staircase a)
      (fun _ => staircase_card_le_rank k a) (rank k a)
      (support_weighted_card F L p ψ k hkp lam a ha hstable)

theorem localVector_projection
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput) :
    keepVariables ℂ (rank k a)
      {fixedAlphabet (inverseFrobenius F L) (rank k a) (rank_pos ha) 1}
      (unitaryVector F L (rank k a) label).val =
      MvPolynomial.rename (fun j =>
        (fixedAlphabet (inverseFrobenius F L) (rank k a) (rank_pos ha) 1,j))
        (localVector F L p ψ k hkp lam a ha hstable).val := by
  change keepVariables ℂ (rank k a)
      {fixedAlphabet (inverseFrobenius F L) (rank k a) (rank_pos ha) 1}
      (FiniteDualSchurPolynomialsR3.unitaryExpression F L (rank k a) label) = _
  rw [SourceUniformIdentityProjectionR6.unitary_identity_projection
    F L p ψ k hkp lam a ha hstable]
  change _ = MvPolynomial.rename _
    ((-1 : ℂ)^((rank k a)/2 + k * FiniteGreenAlphabetR3.partitionStatistic (staircase a)) •
      (castVector ℂ (rank k a) weight (fun _ => staircase a)
        (fun _ => staircase_card_le_rank k a) (rank k a)
        (support_weighted_card F L p ψ k hkp lam a ha hstable)).val)
  rw [castVector_val ℂ (rank k a) weight (fun _ => staircase a)
    (fun _ => staircase_card_le_rank k a) (rank k a)
    (support_weighted_card F L p ψ k hkp lam a ha hstable) hdual
    (fun o => (FiniteTorusDualLabelsR3.degree_bounds _ _ _ _ o.val).1), map_smul,
    SourceUniformIdentityProjectionR6.rename_identity_product L (inverseFrobenius F L)
      (commonLevel (rank k a)) (rank k a) (rank_pos ha) label a]

section ActualAverage
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3
open CenteredUnipotentCharacterValuesR2 OrdinaryUniformSelectorCoordinatesR6
open CenteredThetaCoefficientFunctionalR6 SupportedSingleAlphabetR6 SourcePacketCriterionR6

variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)

local instance : Fintype (normal F K hquad (uniformLengths k a)) := Fintype.ofFinite _
local instance : Finite (CenteredStandardSpecialUnitaryR3.standardSU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

omit [NeZero k] in
theorem original_eta_pairing
    (f : CenteredStandardUnitaryGroupR3.standardGU F K hquad (rank k a) → ℂ) :
    characterInnerProduct
        (eta F K hquad (uniformLengths k a) p : upper F K hquad (uniformLengths k a) → ℂ)
        (fun u => f (StandardUnitaryInductionR3.inclusion F K hquad (uniformLengths k a)
          (rank k a) (sum_lengths_rank k a) u)) =
      characterInnerProduct (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
        (f ∘ CenteredStandardSpecialUnitaryR3.toGU F K hquad (rank k a) ∘
          (unitaryUpper F K hquad k a).subtype) := by
  let E := (UnipotentCharacterCoordinatesR3.specialUnitaryEquiv F K hquad
    (uniformLengths k a) 1 (by decide)).trans
      (OrdinaryUniformBetaCoordinatesR6.unitaryUpperEquiv F K hquad k a)
  have he (u : upper F K hquad (uniformLengths k a)) :
      unitaryEta F K hquad k a p (E u) = eta F K hquad (uniformLengths k a) p u := by
    change unitaryEta F K hquad k a p
      (OrdinaryUniformBetaCoordinatesR6.unitaryUpperEquiv F K hquad k a _) = _
    rw [OrdinaryUniformBetaCoordinatesR6.unitaryEta_original]
    exact SourceUnitaryStaircaseIsotypicR3.eta_original F K hquad (uniformLengths k a) p u
  have hv (u : upper F K hquad (uniformLengths k a)) :
      CenteredStandardSpecialUnitaryR3.toGU F K hquad (rank k a) (E u).val =
        StandardUnitaryInductionR3.inclusion F K hquad (uniformLengths k a)
          (rank k a) (sum_lengths_rank k a) u := by
    change CenteredStandardSpecialUnitaryR3.toGU F K hquad (rank k a)
      (OrdinaryUniformBetaCoordinatesR6.unitaryUpperEquiv F K hquad k a _).val = _
    rw [OrdinaryUniformBetaCoordinatesR6.unitaryUpperEquiv_val,
      ← OrdinaryUniformAmbientCoordinatesR6.unitary_ambient_square]
    rfl
  have hp := VirtualFiberProduct.pairing_comp_equiv E
    (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
    (f ∘ CenteredStandardSpecialUnitaryR3.toGU F K hquad (rank k a) ∘
      (unitaryUpper F K hquad k a).subtype)
  simpa only [Function.comp_def, Subgroup.subtype_apply, he, hv] using hp

omit [NeZero k] in
theorem original_theta_average_pairing
    (f : upper F K hquad (uniformLengths k a) → ℂ) :
    (Nat.card (normal F K hquad (uniformLengths k a)) : ℂ)⁻¹ *
      ∑ u : normal F K hquad (uniformLengths k a),
        (theta F K hquad (uniformLengths k a) p u⁻¹ : ℂ) * f u.val =
      ((eta F K hquad (uniformLengths k a) p).degree : ℂ) *
        characterInnerProduct (eta F K hquad (uniformLengths k a) p :
          upper F K hquad (uniformLengths k a) → ℂ) f := by
  exact HeisenbergProjectorNormalizationR4.theta_average_eq_degree_mul_pairing
    (normal F K hquad (uniformLengths k a)) (theta F K hquad (uniformLengths k a) p)
    (theta_invariant F K hquad (uniformLengths k a) p)
    (commutator_mem_normal F K hquad (uniformLengths k a))
    (theta_radical F K hquad (uniformLengths k a) p) f

include hs hdual in
theorem original_rho_theta_average :
    (Nat.card (normal F K hquad (uniformLengths k a)) : ℂ)⁻¹ *
      ∑ u : normal F K hquad (uniformLengths k a),
        (theta F K hquad (uniformLengths k a) p u⁻¹ : ℂ) *
        unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
          (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)
          (StandardUnitaryInductionR3.inclusion F K hquad (uniformLengths k a)
            (rank k a) (sum_lengths_rank k a) u.val) =
      unitaryThetaFunctional F K hquad (uniformLengths k a) L e hJordan
        (by rw [sum_lengths_rank]; exact rank_pos ha) p h hb (rank k a)
        (le_of_eq (sum_lengths_rank k a))
        (castSpace (rank k a) (sum_lengths_rank k a).symm
          (localVector F L p ψ k hkp lam a ha hstable)) := by
  exact FullDualUnitaryThetaAverageR6.theta_average_of_projection_rank
    h hb hs F K L hquad e hJordan (uniformLengths k a) (rank k a)
    (sum_lengths_rank k a) (rank_pos ha) p hGU label
    (localVector F L p ψ k hkp lam a ha hstable)
    (localVector_projection F L p ψ k hkp lam a ha hstable hdual)

include hs hdual in
theorem original_rho_eta_coefficient :
    unitaryThetaFunctional F K hquad (uniformLengths k a) L e hJordan
        (by rw [sum_lengths_rank]; exact rank_pos ha) p h hb (rank k a)
        (le_of_eq (sum_lengths_rank k a))
        (castSpace (rank k a) (sum_lengths_rank k a).symm
          (localVector F L p ψ k hkp lam a ha hstable)) =
      ((eta F K hquad (uniformLengths k a) p).degree : ℂ) *
        characterInnerProduct
          (eta F K hquad (uniformLengths k a) p : upper F K hquad (uniformLengths k a) → ℂ)
          (fun u => unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
            (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)
            (StandardUnitaryInductionR3.inclusion F K hquad (uniformLengths k a)
              (rank k a) (sum_lengths_rank k a) u)) := by
  rw [← original_rho_theta_average F L p ψ k hkp lam a ha hstable
    K hquad e h hb hs hdual hJordan hGU]
  exact original_theta_average_pairing F p k a K hquad
    (fun u => unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)
      (StandardUnitaryInductionR3.inclusion F K hquad (uniformLengths k a)
        (rank k a) (sum_lengths_rank k a) u))

include hs hdual in
theorem original_rho_canonical_eta_coefficient :
    unitaryThetaFunctional F K hquad (uniformLengths k a) L e hJordan
        (by rw [sum_lengths_rank]; exact rank_pos ha) p h hb (rank k a)
        (le_of_eq (sum_lengths_rank k a))
        (castSpace (rank k a) (sum_lengths_rank k a).symm
          (localVector F L p ψ k hkp lam a ha hstable)) =
      ((eta F K hquad (uniformLengths k a) p).degree : ℂ) *
        characterInnerProduct (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
          ((unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
            (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) ∘
            CenteredStandardSpecialUnitaryR3.toGU F K hquad (rank k a) ∘
            (unitaryUpper F K hquad k a).subtype) := by
  rw [original_rho_eta_coefficient F L p ψ k hkp lam a ha hstable
    K hquad e h hb hs hdual hJordan hGU,
    original_eta_pairing]

end ActualAverage
end Feit.SourceUniformUnitaryThetaFunctionalR6
