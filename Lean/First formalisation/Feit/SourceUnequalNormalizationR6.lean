import Feit.SourceScalarNormalizationR6
import Feit.SourceUniformScalarArithmeticR6
import Feit.SourcePacketCriterionR6
import Feit.FiniteSourceTwoColourTranslateR6
import Feit.SourcePacketTwoColourR6

/-! The actual source normalization at unequal_staircases.tex61-68. A normalized
parameter is constructed through the original psi and yields exactly the same
SL/SU constituent set. Its support stability and all signed-modulus arithmetic conditions
are proved. No normalized-parameter existence or packet equality is assumed. -/

noncomputable section
namespace Feit.SourceUnequalNormalizationR6
open SourceScalarNormalizationR6 SourceUniformScalarArithmeticR6
open SourcePacketCriterionR6 FiniteSourceTwoColourTranslateR6
open SourcePacketTwoColourR6 OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open NilpotentJordanBasisInputR3 FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open SourceScalarDeterminantBridgeR5 FiniteFrobeniusPowerTransformR3 ActualSourceScalarLabelsR5
open ScalarRootJoinCongruenceR3 CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hbsize : 0 < b) (hab : a ≠ b) (hstable : Stable (scalarFrobenius F L) k lam)
  (t : ℤ) (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = primitiveUnit k ^ t)

local instance : NeZero (Nat.card F - 1) := ⟨(linear_modulus_pos F).ne'⟩

include hsep hab hlam in
theorem linear_exists_normalized_packet :
    ∃ (lam0 : Lˣ) (hs : Stable (scalarFrobenius F L) k lam0),
      (ψ lam0).val = chosenRoot k (Nat.card F - 1) 1 t ∧
      linearPacket h hb hJordan hGL F L (rank k a b) (rank_pos ha hbsize) p ψ
        (linearScalarLabel F L p ψ k h2kp lam a b ha hbsize hstable) =
      linearPacket h hb hJordan hGL F L (rank k a b) (rank_pos ha hbsize) p ψ
        (linearScalarLabel F L p ψ k h2kp lam0 a b ha hbsize hs) := by
  obtain ⟨c, hc⟩ := exists_normalized_fixed_scalar k (Nat.card F - 1) 1 t L p ψ
    (scalarFrobenius F L) (Nat.card F : ℤ) (linear_power F L)
    (small_coprime k p h2kp) (linear_modulus_coprime F L p) (Or.inl rfl) (linear_signed_modulus F) lam hlam
  let hs := stable_fixed_scalar_mul k L (scalarFrobenius F L) lam hstable c
  refine ⟨c.val * lam, hs, hc, ?_⟩
  apply (linear_packets_eq_iff_scalar h hb hJordan hGL hsep F L
    (rank k a b) (rank_pos ha hbsize) p ψ _ _).mpr
  refine ⟨c, ?_⟩
  exact ((labels_scalar_eq_iff F p ψ (scalarFrobenius F L)
    (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    k h2kp lam (c.val * lam) hstable hs a b ha hbsize hab c).mpr rfl).symm
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [IsAlgClosed L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hbsize : 0 < b) (hab : a ≠ b) (hstable : Stable (inverseFrobenius F L) k lam)
  (t : ℤ) (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = primitiveUnit k ^ t)

local instance : NeZero (Nat.card F + 1) := ⟨(unitary_modulus_pos F).ne'⟩
local instance : Finite (standardGU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hsep hab hlam in
theorem unitary_exists_normalized_packet :
    ∃ (lam0 : Lˣ) (hs : Stable (inverseFrobenius F L) k lam0),
      (ψ lam0).val = chosenRoot k (Nat.card F + 1) (-1) t ∧
      unitaryPacket h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbsize) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam a b ha hbsize hstable) =
      unitaryPacket h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbsize) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam0 a b ha hbsize hs) := by
  obtain ⟨c, hc⟩ := exists_normalized_fixed_scalar k (Nat.card F + 1) (-1) t L p ψ
    (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_power F L)
    (small_coprime k p h2kp) (unitary_modulus_coprime F L p) (Or.inr rfl) (unitary_signed_modulus F) lam hlam
  let hs := stable_fixed_scalar_mul k L (inverseFrobenius F L) lam hstable c
  refine ⟨c.val * lam, hs, hc, ?_⟩
  apply (unitary_packets_eq_iff_scalar h hb hJordan hGU hsep F K L hquad e
    (rank k a b) (rank_pos ha hbsize) p ψ _ _).mpr
  refine ⟨c, ?_⟩
  exact ((labels_scalar_eq_iff F p ψ (inverseFrobenius F L)
    (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    k h2kp lam (c.val * lam) hstable hs a b ha hbsize hab c).mpr rfl).symm
end Unitary

end Feit.SourceUnequalNormalizationR6
