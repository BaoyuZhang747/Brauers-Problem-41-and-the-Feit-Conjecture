import Feit.SourceUniformCyclotomicPacketR6
import Feit.SourcePacketCyclotomicFieldsR6
import Feit.OrdinaryPacketStabilizerR6
import Feit.CyclotomicPacketFixedFieldR6
import Feit.PrimitivePowerValueFieldR3

/-! The field fixed by the actual setwise coefficient stabilizer of the
uniform staircase constituent packet is Q(zeta_r), as in
uniform_staircases.tex52. Only k coprime to p is used, including characteristic two. The original lambda and the literal source psi are retained.
The prescribed-exponent criterion is instantiated by its proved canonical
character/constituent theorem. No individual-constituent field, beta value,
normalization of lambda, or complex-automorphism extension is assumed. -/

noncomputable section
namespace Feit.SourceUniformCyclotomicFieldsR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NilpotentJordanBasisInputR3 OrdinaryUniformTorusLabelR6
open OrdinaryUniformRootCosetR6 SourceScalarCyclotomicExponentR6
open OrdinaryPacketStabilizerR6 SourceUniformCyclotomicPacketR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hbasis hJordan)
  (hsep : LinearFormulaInjectivityInput h hbasis hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (t : ℤ)
  (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)

include hsep hlam in
theorem linear_packet_fixedField :
    packetFixedField hSL
      (linearPacket h hbasis hJordan hGL F L (rank k a) (rank_pos ha) p ψ
        (linearScalarLabel F L p ψ k hkp lam a ha hstable)) =
      cyclotomicField (Nat.gcd k (Nat.card F - 1) /
        Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) := by
  obtain ⟨N, hN, hw⟩ := SourcePacketCyclotomicFieldsR6.psiValue_exists_order L p ψ lam
  apply CyclotomicPacketFixedFieldR6.fixedField_map_eq_cyclotomic
    _ (psiValue L p ψ lam) N hN hw _
    (PrimitivePowerValueFieldR3.quotient_gcd_pos
      (Nat.gcd_pos_of_pos_left (Nat.card F - 1) (NeZero.pos k)) t.natAbs)
  intro σ u hu
  rw [mem_packetStabilizer]
  apply linear_packet_fixed_iff_reduced_dvd h hbasis hJordan hGL hsep F L p ψ
    k hkp lam a ha hstable hSL σ u t _ hlam
  simpa only [IntermediateField.coe_pow, psiValue_coe] using
    congrArg (fun z : cyclotomicClosure => (z : ℂ)) hu
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hbasis hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hbasis hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (t : ℤ)
  (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)

local instance : Finite (standardGU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a)))

include hsep hlam in
theorem unitary_packet_fixedField :
    packetFixedField hSU
      (unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
        (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) =
      cyclotomicField (Nat.gcd k (Nat.card F + 1) /
        Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) := by
  obtain ⟨N, hN, hw⟩ := SourcePacketCyclotomicFieldsR6.psiValue_exists_order L p ψ lam
  apply CyclotomicPacketFixedFieldR6.fixedField_map_eq_cyclotomic
    _ (psiValue L p ψ lam) N hN hw _
    (PrimitivePowerValueFieldR3.quotient_gcd_pos
      (Nat.gcd_pos_of_pos_left (Nat.card F + 1) (NeZero.pos k)) t.natAbs)
  intro σ u hu
  rw [mem_packetStabilizer]
  apply unitary_packet_fixed_iff_reduced_dvd h hbasis hJordan hGU hsep F K L hquad e p ψ
    k hkp lam a ha hstable σ u t _ hlam hSU
  simpa only [IntermediateField.coe_pow, psiValue_coe] using
    congrArg (fun z : cyclotomicClosure => (z : ℂ)) hu
end Unitary

end Feit.SourceUniformCyclotomicFieldsR6
