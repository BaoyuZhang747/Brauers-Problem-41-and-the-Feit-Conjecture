import Feit.FullGreenCharacterFieldStabilizersR5
import Feit.FullGreenCharacterInjectivityR5

/-! Exact field fixers are genuine dual-label fixers, conditional only on the
separately approved sign-specific formula-injectivity input in addition to the
existing full Green, Hall--Littlewood and nilpotent Jordan inputs.

Pre-use source/standards approval:
resume5-full-dual-classification-input-code-scope.json and
resume5-full-dual-classification-input-standards-approval.json
(SHA256 8715df4213471348d911c0717009c1e03adb693d40718f85fc8f71c1b3cfc936).
Exhaustion is not used. These are fixers of literal actual character fields
under complex rational coefficient automorphisms. There is no identification
with the manuscript scalar labels under a fixed psi, cyclotomic field equality,
or individual restricted-constituent field assertion. -/

noncomputable section
namespace Feit.FullGreenCharacterLabelFieldsR5
open FullGreenCharacterFormulaInputR4 FullGreenFormulaCharactersR4
open FullGreenFormulaClassificationInputR5 FullGreenCharacterInjectivityR5
open FullGreenCharacterFieldStabilizersR5
open FiniteTorusDualLabelsR3 FiniteTorusGaloisLabelsR4
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

theorem linearCharacter_fixes_field_iff_label_fixed
    (hGL : LinearCharacterFormulaInput h hb hJordan)
    (hsep : LinearFormulaInjectivityInput h hb hJordan)
    (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (n : ℕ) (hn : 0 < n) (lam : LinearLabels F L n) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (∀ z ∈ (linearCharacter h hb hJordan hGL F L n hn lam).field, σ z = z) ↔
      linearLabels F L n σ lam = lam :=
  (linearCharacter_fixes_field_iff h hb hJordan hGL F L n hn lam σ).trans
    (linearCharacter_injective h hb hJordan hGL hsep F L n hn).eq_iff

theorem unitaryCharacter_fixes_field_iff_label_fixed
    (hGU : UnitaryCharacterFormulaInput h hb hJordan)
    (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
    (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
    (n : ℕ) (hn : 0 < n) (lam : UnitaryLabels F L n) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    (∀ z ∈ (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam).field,
      σ z = z) ↔ unitaryLabels F L n σ lam = lam :=
  (unitaryCharacter_fixes_field_iff h hb hJordan hGU F K L hquad e n hn lam σ).trans
    (unitaryCharacter_injective h hb hJordan hGU hsep F K L hquad e n hn).eq_iff

end Feit.FullGreenCharacterLabelFieldsR5
