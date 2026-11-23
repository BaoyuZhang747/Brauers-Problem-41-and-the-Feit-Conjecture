import Feit.SourcePacketCriterionR6
import Feit.OrdinaryCyclotomicPacketsR6
import Feit.SourceScalarCyclotomicLabelsR6
import Feit.FullGreenCharacterCyclotomicR6

/-! Actual coefficient images of the source GL/SL and GU/SU restriction
packets for arbitrary automorphisms of the concrete cyclotomic closure.
The same fixed psi identifies actual scalar labels with genuine dual labels.
Canonical full Green value covariance supplies the upper irreducible;
the proved integer character pairing transports the actual constituent set.
Only the lower-group Brauer input defines its coefficient permutation.
This is the coefficient packet step of Eq. 6.3; no individual constituent
field or source coset congruence is a premise or conclusion here. -/

noncomputable section
namespace Feit.SourcePacketCyclotomicR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 ActualSourceScalarLabelsR5
open SourceScalarCyclotomicLabelsR6 FullGreenCharacterCyclotomicR6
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
  (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (lam : LinearScalarLabels F L n)

theorem linear_coefficient_apply (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    linearRho h hb hJordan hGL F L n hn p ψ (linearScalarPower F L p ψ n σ lam) g =
      (σ ((linearRho h hb hJordan hGL F L n hn p ψ lam).closureValue g) : ℂ) := by
  unfold linearRho
  rw [linearLabelsEquiv_power]
  exact linearCharacter_galois_apply h hb hJordan F L hGL n hn σ _ g

/-- The actual image of the SL constituent set under the closure action. -/
theorem linear_packet_image
    (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin n) F)) :
    Irr.galoisConjugate hSL σ '' linearPacket h hb hJordan hGL F L n hn p ψ lam =
      linearPacket h hb hJordan hGL F L n hn p ψ (linearScalarPower F L p ψ n σ lam) :=
  OrdinaryCyclotomicPacketsR6.packet_image_of_values Matrix.SpecialLinearGroup.toGL σ
    (linearRho h hb hJordan hGL F L n hn p ψ lam)
    (linearRho h hb hJordan hGL F L n hn p ψ (linearScalarPower F L p ψ n σ lam)) hSL
    (linear_coefficient_apply h hb hJordan hGL F L n hn p ψ σ lam)

include hsep in
/-- Fixing the actual SL constituent set is equivalent to the proved scalar
translate condition on the same genuine source label. -/
theorem linear_packet_fixed_iff_scalar
    (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin n) F)) :
    Irr.galoisConjugate hSL σ '' linearPacket h hb hJordan hGL F L n hn p ψ lam =
        linearPacket h hb hJordan hGL F L n hn p ψ lam ↔
      ∃ c : fixedTorus (scalarFrobenius F L) 1,
        linearScalarPower F L p ψ n σ lam = linearScalarAction F L p ψ n c lam := by
  rw [linear_packet_image h hb hJordan hGL F L n hn p ψ σ lam hSL, eq_comm]
  exact linear_packets_eq_iff_scalar h hb hJordan hGL hsep F L n hn p ψ _ _

end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (n : ℕ) (hn : 0 < n) (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (lam : UnitaryScalarLabels F L n)

local instance : Finite (standardGU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem unitary_coefficient_apply (g : standardGU F K hquad n) :
    unitaryRho h hb hJordan hGU F K L hquad e n hn p ψ
        (unitaryScalarPower F L p ψ n σ lam) g =
      (σ ((unitaryRho h hb hJordan hGU F K L hquad e n hn p ψ lam).closureValue g) : ℂ) := by
  unfold unitaryRho
  rw [unitaryLabelsEquiv_power]
  exact unitaryCharacter_galois_apply h hb hJordan F K L hquad e hGU n hn σ _ g

/-- The actual image of the SU constituent set, with the exact original e. -/
theorem unitary_packet_image (hSU : BrauerRealisationInput (standardSU F K hquad n)) :
    Irr.galoisConjugate hSU σ '' unitaryPacket h hb hJordan hGU F K L hquad e n hn p ψ lam =
      unitaryPacket h hb hJordan hGU F K L hquad e n hn p ψ
        (unitaryScalarPower F L p ψ n σ lam) :=
  OrdinaryCyclotomicPacketsR6.packet_image_of_values (toGU F K hquad n) σ
    (unitaryRho h hb hJordan hGU F K L hquad e n hn p ψ lam)
    (unitaryRho h hb hJordan hGU F K L hquad e n hn p ψ
      (unitaryScalarPower F L p ψ n σ lam)) hSU
    (unitary_coefficient_apply h hb hJordan hGU F K L hquad e n hn p ψ σ lam)

include hsep in
theorem unitary_packet_fixed_iff_scalar (hSU : BrauerRealisationInput (standardSU F K hquad n)) :
    Irr.galoisConjugate hSU σ '' unitaryPacket h hb hJordan hGU F K L hquad e n hn p ψ lam =
        unitaryPacket h hb hJordan hGU F K L hquad e n hn p ψ lam ↔
      ∃ c : fixedTorus (inverseFrobenius F L) 1,
        unitaryScalarPower F L p ψ n σ lam = unitaryScalarAction F L p ψ n c lam := by
  rw [unitary_packet_image h hb hJordan hGU F K L hquad e n hn p ψ σ lam hSU, eq_comm]
  exact unitary_packets_eq_iff_scalar h hb hJordan hGU hsep F K L hquad e n hn p ψ _ _

end Unitary
end Feit.SourcePacketCyclotomicR6
