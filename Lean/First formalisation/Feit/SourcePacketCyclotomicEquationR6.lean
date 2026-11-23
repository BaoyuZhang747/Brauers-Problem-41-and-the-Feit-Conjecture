import Feit.SourcePacketCyclotomicR6
import Feit.SourceTwoColourCyclotomicPowerR6

/-! Eq. 6.3's actual constituent-packet stabilizer under an arbitrary
automorphism of the concrete cyclotomic closure. The original lambda, both
unequal staircase colours, fixed psi and exact GU embedding are retained.
The prescribed exponent is required only on the original psi(lambda).
Canonical character covariance, actual constituent transport and the scalar
coset congruence are proved dependencies. The lower-group Brauer input defines
its coefficient permutation. No upper Brauer input, complex-automorphism
extension, packet-return premise or individual-constituent field is used.
The separate geometric source-label association identifies the family. -/

noncomputable section
namespace Feit.SourcePacketCyclotomicEquationR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 SourcePacketCyclotomicR6 SourcePacketTwoColourR6
open ActualSourceScalarLabelsR5 SourceScalarCyclotomicLabelsR6
open FiniteTorusCharacterFourierR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 NilpotentJordanBasisInputR3
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open ScalarRootJoinCongruenceR3 SourceScalarCyclotomicExponentR6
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
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (u : ℕ) (t : ℤ)
  (hu : (σ (psiValue L p ψ lam) : ℂ) = ((ψ lam).val : ℂ) ^ u)
  (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = primitiveUnit k ^ t)

include hsep hab hu hlam in
theorem linear_packet_fixed_iff_gcd_dvd :
    Irr.galoisConjugate hSL σ ''
      linearPacket h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable) =
      linearPacket h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable) ↔
      (Nat.gcd k (Nat.card F - 1) : ℤ) ∣ t * ((u : ℤ) - 1) := by
  rw [linear_packet_fixed_iff_scalar h hbasis hJordan hGL hsep F L
    (rank k a b) (rank_pos ha hb) p ψ σ _ hSL]
  have habs : ((Nat.card F : ℤ) - 1).natAbs = Nat.card F - 1 := by
    have hq : 1 ≤ Nat.card F := Nat.card_pos
    rw [show (Nat.card F : ℤ) - 1 = ((Nat.card F - 1 : ℕ) : ℤ) by omega]
    exact Int.natAbs_natCast _
  simpa only [linearScalarPower, linearScalarAction, linearScalarLabel, habs] using
    SourceTwoColourCyclotomicPowerR6.labels_power_exists_scalar_iff_gcd F L p ψ
      (scalarFrobenius F L) (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
      k h2kp lam hstable a b ha hb hab σ u hu t hlam

include hsep hab hu hlam in
theorem linear_packet_fixed_iff_reduced_dvd :
    Irr.galoisConjugate hSL σ ''
      linearPacket h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable) =
      linearPacket h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable) ↔
      ((Nat.gcd k (Nat.card F - 1) /
        Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs : ℕ) : ℤ) ∣ ((u : ℤ) - 1) := by
  rw [linear_packet_fixed_iff_gcd_dvd h hbasis hJordan hGL hsep F L p ψ
    k h2kp lam a b ha hb hab hstable hSL σ u t hu hlam]
  exact reduced_gcd_dvd_iff (Nat.gcd_pos_of_pos_left (Nat.card F - 1) (NeZero.pos k))
    t ((u : ℤ) - 1)
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hbasis hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hbasis hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (u : ℕ) (t : ℤ)
  (hu : (σ (psiValue L p ψ lam) : ℂ) = ((ψ lam).val : ℂ) ^ u)
  (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = primitiveUnit k ^ t)

local instance : Finite (standardGU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a b)))

include hsep hab hu hlam in
theorem unitary_packet_fixed_iff_gcd_dvd :
    Irr.galoisConjugate hSU σ ''
      unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable) =
      unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable) ↔
      (Nat.gcd k (Nat.card F + 1) : ℤ) ∣ t * ((u : ℤ) - 1) := by
  rw [unitary_packet_fixed_iff_scalar h hbasis hJordan hGU hsep F K L hquad e
    (rank k a b) (rank_pos ha hb) p ψ σ _ hSU]
  have habs : (-(Nat.card F : ℤ) - 1).natAbs = Nat.card F + 1 := by
    rw [show -(Nat.card F : ℤ) - 1 = -((Nat.card F + 1 : ℕ) : ℤ) by push_cast; ring]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
  simpa only [unitaryScalarPower, unitaryScalarAction, unitaryScalarLabel, habs] using
    SourceTwoColourCyclotomicPowerR6.labels_power_exists_scalar_iff_gcd F L p ψ
      (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
      k h2kp lam hstable a b ha hb hab σ u hu t hlam

include hsep hab hu hlam in
theorem unitary_packet_fixed_iff_reduced_dvd :
    Irr.galoisConjugate hSU σ ''
      unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable) =
      unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable) ↔
      ((Nat.gcd k (Nat.card F + 1) /
        Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs : ℕ) : ℤ) ∣ ((u : ℤ) - 1) := by
  rw [unitary_packet_fixed_iff_gcd_dvd h hbasis hJordan hGU hsep F K L hquad e p ψ
    k h2kp lam a b ha hb hab hstable σ u t hu hlam hSU]
  exact reduced_gcd_dvd_iff (Nat.gcd_pos_of_pos_left (Nat.card F + 1) (NeZero.pos k))
    t ((u : ℤ) - 1)
end Unitary
end Feit.SourcePacketCyclotomicEquationR6
