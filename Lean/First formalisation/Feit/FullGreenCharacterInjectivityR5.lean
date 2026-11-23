import Feit.FullGreenFormulaClassificationInputR5
import Feit.FullGreenCharacterGaloisR5

/-! Actual full-dual character injectivity and exact coefficient stabilizers.

The only new published hypothesis used for each sign is its separately
approved literal formula-injectivity input. Actual characters are supplied by
the unchanged R4 existence comparison. Exhaustion is not an argument or a
dependency of these proofs. Genuine inverse-pullback label covariance is the
already-proved R4/R5 coefficient action, not an input.

Pre-use approval: resume5-full-dual-classification-input-standards-approval.json
(SHA256 8715df4213471348d911c0717009c1e03adb693d40718f85fc8f71c1b3cfc936),
with source scope resume5-full-dual-classification-input-code-scope.json and
independent gate250. The published separation references are Macdonald IV.4
(4.1) and Schur basis, printed 276/278; Thiem--Vinroot Propositions 4.1--4.2,
printed 716, retaining the printed 721 transpose and printed 721--722 sign.

These statements concern genuine finite dual-character labels. They do not
identify manuscript scalar support under a chosen prime-to-p root map, compute
determinant selftwists, or assert constituent fields or manuscript conclusions.
-/

noncomputable section
namespace Feit.FullGreenCharacterInjectivityR5
open FullGreenCharacterFormulaInputR4 FullGreenFormulaCharactersR4
open FullGreenFormulaClassificationInputR5 FullGreenCharacterGaloisR5
open FiniteTorusDualLabelsR3 FiniteTorusGaloisLabelsR4
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (hn : 0 < n)

include hsep

/-- Equality of actual irreducible characters gives equality of their literal
formula functions, where the approved separation hypothesis applies. -/
theorem linearCharacter_injective :
    Function.Injective (linearCharacter h hb hJordan hGL F L n hn) := by
  intro lam mu he
  apply hsep F L n hn
  exact congrArg (fun χ : Irr ((Matrix (Fin n) (Fin n) F)ˣ) =>
    (χ : (Matrix (Fin n) (Fin n) F)ˣ → ℂ)) he

theorem linearCharacter_galois_eq_iff (σ : ℂ ≃ₐ[ℚ] ℂ)
    (lam : LinearLabels F L n) :
    linearCharacter h hb hJordan hGL F L n hn (linearLabels F L n σ lam) =
        linearCharacter h hb hJordan hGL F L n hn lam ↔
      linearLabels F L n σ lam = lam :=
  (linearCharacter_injective h hb hJordan hGL hsep F L n hn).eq_iff

/-- The coefficient stabilizer is now exactly the genuine label stabilizer;
the missing implication uses only formula injectivity, not exhaustion. -/
theorem linearCharacter_coefficient_fixed_iff (σ : ℂ ≃ₐ[ℚ] ℂ)
    (lam : LinearLabels F L n) :
    (∀ g, σ (linearCharacter h hb hJordan hGL F L n hn lam g) =
      linearCharacter h hb hJordan hGL F L n hn lam g) ↔
        linearLabels F L n σ lam = lam := by
  rw [← linearCharacter_galois_eq_iff h hb hJordan hGL hsep F L n hn σ lam,
    Irr.eq_iff]
  simp only [linearCharacter_galois_apply]

end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (n : ℕ) (hn : 0 < n)

include hsep

theorem unitaryCharacter_injective :
    Function.Injective (unitaryCharacter h hb hJordan hGU F K L hquad e n hn) := by
  intro lam mu he
  apply hsep F K L hquad e n hn
  exact congrArg (fun χ : Irr (standardGU F K hquad n) =>
    (χ : standardGU F K hquad n → ℂ)) he

theorem unitaryCharacter_galois_eq_iff (σ : ℂ ≃ₐ[ℚ] ℂ)
    (lam : UnitaryLabels F L n) :
    unitaryCharacter h hb hJordan hGU F K L hquad e n hn
        (unitaryLabels F L n σ lam) =
      unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam ↔
        unitaryLabels F L n σ lam = lam :=
  (unitaryCharacter_injective h hb hJordan hGU hsep F K L hquad e n hn).eq_iff

theorem unitaryCharacter_coefficient_fixed_iff (σ : ℂ ≃ₐ[ℚ] ℂ)
    (lam : UnitaryLabels F L n) :
    (∀ g, σ (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam g) =
      unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam g) ↔
        unitaryLabels F L n σ lam = lam := by
  rw [← unitaryCharacter_galois_eq_iff h hb hJordan hGU hsep F K L hquad e n hn σ lam,
    Irr.eq_iff]
  simp only [unitaryCharacter_galois_apply]

end Unitary
end Feit.FullGreenCharacterInjectivityR5
