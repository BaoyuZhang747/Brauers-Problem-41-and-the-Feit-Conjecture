import Feit.SourcePacketCriterionR6
import Feit.SourceScalarGaloisLabelsR5
import Feit.FullGreenCharacterGaloisR5

/-! The actual coefficient-character packet test for Eq. 6.3 and the uniform
packet argument. Coefficient-transformed actual irreducibles are constructed
from the proved full Green covariance. The resulting criterion is equality
of actual restricted-constituent sets, before any coset or congruence step.
It says nothing about the field of an individual constituent. -/

noncomputable section
namespace Feit.SourcePacketGaloisR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open FullGreenCharacterGaloisR5 SourcePacketCriterionR6
open ActualSourceScalarLabelsR5 SourceScalarGaloisLabelsR5
open FiniteTorusCharacterFourierR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 NilpotentJordanBasisInputR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (hn : 0 < n) (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (σ : ℂ ≃ₐ[ℚ] ℂ) (lam : LinearScalarLabels F L n)

/-- Literal values of rho^sigma, with no Galois-covariance premise. -/
theorem linear_coefficient_apply (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    linearRho h hb hJordan hGL F L n hn p ψ (linearScalarPower F L p ψ n σ lam) g =
      σ (linearRho h hb hJordan hGL F L n hn p ψ lam g) := by
  unfold linearRho
  rw [linearLabelsEquiv_power]
  exact linearCharacter_galois_apply h hb hJordan F L hGL n hn σ _ g

/-- The actual irreducible with these coefficient-transformed values is unique. -/
theorem linear_coefficient_unique (rhoSigma : Irr ((Matrix (Fin n) (Fin n) F)ˣ))
    (hv : ∀ g, rhoSigma g = σ (linearRho h hb hJordan hGL F L n hn p ψ lam g)) :
    rhoSigma = linearRho h hb hJordan hGL F L n hn p ψ
      (linearScalarPower F L p ψ n σ lam) := by
  apply Irr.ext
  intro g
  exact (hv g).trans (linear_coefficient_apply h hb hJordan hGL F L n hn p ψ σ lam g).symm

include hsep in
/-- Eq. 6.3's actual packet semantics, prior to identifying its coloured cosets. -/
theorem linear_coefficient_packet_iff_scalar :
    linearPacket h hb hJordan hGL F L n hn p ψ lam =
        linearPacket h hb hJordan hGL F L n hn p ψ
          (linearScalarPower F L p ψ n σ lam) ↔
      ∃ c : fixedTorus (scalarFrobenius F L) 1,
        linearScalarPower F L p ψ n σ lam = linearScalarAction F L p ψ n c lam :=
  linear_packets_eq_iff_scalar h hb hJordan hGL hsep F L n hn p ψ _ _

end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (n : ℕ) (hn : 0 < n) (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (σ : ℂ ≃ₐ[ℚ] ℂ) (lam : UnitaryScalarLabels F L n)

theorem unitary_coefficient_apply (g : standardGU F K hquad n) :
    unitaryRho h hb hJordan hGU F K L hquad e n hn p ψ
        (unitaryScalarPower F L p ψ n σ lam) g =
      σ (unitaryRho h hb hJordan hGU F K L hquad e n hn p ψ lam g) := by
  unfold unitaryRho
  rw [unitaryLabelsEquiv_power]
  exact unitaryCharacter_galois_apply h hb hJordan F K L hquad e hGU n hn σ _ g

theorem unitary_coefficient_unique (rhoSigma : Irr (standardGU F K hquad n))
    (hv : ∀ g, rhoSigma g = σ (unitaryRho h hb hJordan hGU F K L hquad e n hn p ψ lam g)) :
    rhoSigma = unitaryRho h hb hJordan hGU F K L hquad e n hn p ψ
      (unitaryScalarPower F L p ψ n σ lam) := by
  apply Irr.ext
  intro g
  exact (hv g).trans
    (unitary_coefficient_apply h hb hJordan hGU F K L hquad e n hn p ψ σ lam g).symm

include hsep in
theorem unitary_coefficient_packet_iff_scalar :
    unitaryPacket h hb hJordan hGU F K L hquad e n hn p ψ lam =
        unitaryPacket h hb hJordan hGU F K L hquad e n hn p ψ
          (unitaryScalarPower F L p ψ n σ lam) ↔
      ∃ c : fixedTorus (inverseFrobenius F L) 1,
        unitaryScalarPower F L p ψ n σ lam = unitaryScalarAction F L p ψ n c lam :=
  unitary_packets_eq_iff_scalar h hb hJordan hGU hsep F K L hquad e n hn p ψ _ _

end Unitary
end Feit.SourcePacketGaloisR6
