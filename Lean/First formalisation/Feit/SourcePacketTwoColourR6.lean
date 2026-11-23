import Feit.SourcePacketGaloisR6
import Feit.FiniteSourceTwoColourPowerR6

/-! The actual GL/SL and GU/SU packet criterion for the literal unequal
two-colour support. Both colours, the original lambda and the derived rank
are retained. This is the source-family semantic composition toward Eq. 6.3;
its right side is a proved equality of the original small cosets under an
actual determinant scalar. Congruence arithmetic and identification with the
manuscript geometric rho are separate obligations, not inputs here. -/

noncomputable section
namespace Feit.SourcePacketTwoColourR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 SourcePacketGaloisR6
open ActualSourceScalarLabelsR5 SourceScalarGaloisLabelsR5
open FiniteTorusCharacterFourierR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 NilpotentJordanBasisInputR3
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open FiniteSourceTwoColourPowerR6

section Labels
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b)

/-- Both staircase colours on the original actual split-Frobenius cosets. -/
abbrev linearScalarLabel (hstable : Stable (scalarFrobenius F L) k lam) :
    LinearScalarLabels F L (rank k a b) :=
  labels (scalarFrobenius F L) k lam hstable F p ψ h2kp a b ha hb

/-- Both staircase colours on the original actual inverse-Frobenius cosets. -/
abbrev unitaryScalarLabel (hstable : Stable (inverseFrobenius F L) k lam) :
    UnitaryScalarLabels F L (rank k a b) :=
  labels (inverseFrobenius F L) k lam hstable F p ψ h2kp a b ha hb

omit h2kp lam ha hb in
abbrev linearExponent (σ : ℂ ≃ₐ[ℚ] ℂ) : ℕ :=
  sourceExponent F p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) k a b σ

omit h2kp lam ha hb in
abbrev unitaryExponent (σ : ℂ ≃ₐ[ℚ] ℂ) : ℕ :=
  sourceExponent F p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) k a b σ

end Labels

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
  (hstable : Stable (scalarFrobenius F L) k lam) (σ : ℂ ≃ₐ[ℚ] ℂ)

include hsep hab in
theorem linear_packet_iff_coset_translate :
    linearPacket h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable) =
      linearPacket h hbasis hJordan hGL F L (rank k a b) (rank_pos ha hb) p ψ
        (linearScalarPower F L p ψ (rank k a b) σ
          (linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ↔
      ∃ c : fixedTorus (scalarFrobenius F L) 1,
        coset k (c.val * lam) = coset k (lam ^ linearExponent F L p ψ k a b σ) := by
  rw [linear_coefficient_packet_iff_scalar h hbasis hJordan hGL hsep F L
    (rank k a b) (rank_pos ha hb) p ψ σ]
  apply exists_congr
  intro c
  exact labels_power_eq_scalar_iff F p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
    (linear_power F L) (linear_cast_zero F L) k h2kp lam hstable a b ha hb hab σ c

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
  (hstable : Stable (inverseFrobenius F L) k lam) (σ : ℂ ≃ₐ[ℚ] ℂ)

include hsep hab in
theorem unitary_packet_iff_coset_translate :
    unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable) =
      unitaryPacket h hbasis hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hb) p ψ
        (unitaryScalarPower F L p ψ (rank k a b) σ
          (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)) ↔
      ∃ c : fixedTorus (inverseFrobenius F L) 1,
        coset k (c.val * lam) = coset k (lam ^ unitaryExponent F L p ψ k a b σ) := by
  rw [unitary_coefficient_packet_iff_scalar h hbasis hJordan hGU hsep F K L hquad e
    (rank k a b) (rank_pos ha hb) p ψ σ]
  apply exists_congr
  intro c
  exact labels_power_eq_scalar_iff F p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) k h2kp lam hstable a b ha hb hab σ c

end Unitary
end Feit.SourcePacketTwoColourR6
