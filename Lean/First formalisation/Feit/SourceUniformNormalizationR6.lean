import Feit.SourceScalarNormalizationR6
import Feit.SourceUniformScalarArithmeticR6
import Feit.SourcePacketCriterionR6
import Feit.FiniteSourceUniformTranslateR6
import Feit.OrdinaryUniformActualLabelsR6

/-! The actual source normalization at uniform_staircases.tex34. A normalized
parameter is constructed through the original psi and yields exactly the same
SL/SU constituent set. Its support stability and all signed-modulus arithmetic conditions
are proved. No normalized-parameter existence or packet equality is assumed. -/

noncomputable section
namespace Feit.SourceUniformNormalizationR6
open SourceScalarNormalizationR6 SourceUniformScalarArithmeticR6
open SourcePacketCriterionR6 FiniteSourceUniformTranslateR6
open OrdinaryUniformActualLabelsR6 OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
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
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (scalarFrobenius F L) k lam)
  (b : ℤ) (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = primitiveUnit k ^ b)

local instance : NeZero (Nat.card F - 1) := ⟨(linear_modulus_pos F).ne'⟩

include hsep hlam in
theorem linear_exists_normalized_packet :
    ∃ (lam0 : Lˣ) (hs : Stable (scalarFrobenius F L) k lam0),
      (ψ lam0).val = chosenRoot k (Nat.card F - 1) 1 b ∧
      linearPacket h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
        (linearScalarLabel F L p ψ k hkp lam a ha hstable) =
      linearPacket h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
        (linearScalarLabel F L p ψ k hkp lam0 a ha hs) := by
  obtain ⟨c, hc⟩ := exists_normalized_fixed_scalar k (Nat.card F - 1) 1 b L p ψ
    (scalarFrobenius F L) (Nat.card F : ℤ) (linear_power F L)
    hkp (linear_modulus_coprime F L p) (Or.inl rfl) (linear_signed_modulus F) lam hlam
  let hs := stable_fixed_scalar_mul k L (scalarFrobenius F L) lam hstable c
  refine ⟨c.val * lam, hs, hc, ?_⟩
  apply (linear_packets_eq_iff_scalar h hb hJordan hGL hsep F L
    (rank k a) (rank_pos ha) p ψ _ _).mpr
  refine ⟨c, ?_⟩
  exact ((labels_scalar_eq_iff F L p ψ (scalarFrobenius F L)
    (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    k hkp lam (c.val * lam) hstable hs a ha c).mpr rfl).symm
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [IsAlgClosed L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (inverseFrobenius F L) k lam)
  (b : ℤ) (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = primitiveUnit k ^ b)

local instance : NeZero (Nat.card F + 1) := ⟨(unitary_modulus_pos F).ne'⟩
local instance : Finite (standardGU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hsep hlam in
theorem unitary_exists_normalized_packet :
    ∃ (lam0 : Lˣ) (hs : Stable (inverseFrobenius F L) k lam0),
      (ψ lam0).val = chosenRoot k (Nat.card F + 1) (-1) b ∧
      unitaryPacket h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
        (unitaryScalarLabel F L p ψ k hkp lam a ha hstable) =
      unitaryPacket h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
        (unitaryScalarLabel F L p ψ k hkp lam0 a ha hs) := by
  obtain ⟨c, hc⟩ := exists_normalized_fixed_scalar k (Nat.card F + 1) (-1) b L p ψ
    (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_power F L)
    hkp (unitary_modulus_coprime F L p) (Or.inr rfl) (unitary_signed_modulus F) lam hlam
  let hs := stable_fixed_scalar_mul k L (inverseFrobenius F L) lam hstable c
  refine ⟨c.val * lam, hs, hc, ?_⟩
  apply (unitary_packets_eq_iff_scalar h hb hJordan hGU hsep F K L hquad e
    (rank k a) (rank_pos ha) p ψ _ _).mpr
  refine ⟨c, ?_⟩
  exact ((labels_scalar_eq_iff F L p ψ (inverseFrobenius F L)
    (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    k hkp lam (c.val * lam) hstable hs a ha c).mpr rfl).symm
end Unitary

end Feit.SourceUniformNormalizationR6
