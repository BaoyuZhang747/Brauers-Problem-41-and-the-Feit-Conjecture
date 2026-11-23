import Feit.FullGreenFormulaCharactersR4
import Feit.FiniteDualGreenGaloisR4

/-! Coefficient Galois covariance of the actual full-dual GL/GU irreducible
characters. The literal formula covariance was proved in R4; the only new
step is its transfer through the approved existence-only full Green inputs.
No Galois covariance, label injectivity, exhaustion, or field conclusion is
assumed. In particular, equality of actual characters is not reversed to
equality of parameters.

The inverse-pullback convention is Schaeffer Fry--Vinroot (2019), Section 2C,
Lemma 2.3, printed 477--478/PDF 7--8, used here as background only. The actual
character realization inputs retain the exact source/standards approvals in
resume4-full-dual-green-input-code-scope.json and
resume4-full-dual-green-input-standards-approval.json, including the separate
norm and inverse-limit corrections. No numbered manuscript result is claimed.
-/

noncomputable section
namespace Feit.FullGreenCharacterGaloisR5
open FullGreenCharacterFormulaInputR4 FullGreenFormulaCharactersR4
open FiniteTorusDualLabelsR3 FiniteTorusGaloisLabelsR4
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

/- The actual label action commutes with equality transport of the rank. -/
omit [IsAlgClosed L] in
theorem linearLabels_cast {n m : ℕ} (hnm : n = m) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (lam : LinearLabels F L n) :
    cast (congrArg (LinearLabels F L) hnm) (linearLabels F L n σ lam) =
      linearLabels F L m σ (cast (congrArg (LinearLabels F L) hnm) lam) := by
  subst m
  rfl

/-- The `Fin n` wrapper retains the same coefficient action after its sole
cardinality cast. No character input is needed for this formula identity. -/
theorem linearValueN_galois (n : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (lam : LinearLabels F L n) (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    FiniteDualGreenMatrixValuesR4.linearValueN h hb F L hJordan n
        (linearLabels F L n σ lam) g =
      σ (FiniteDualGreenMatrixValuesR4.linearValueN h hb F L hJordan n lam g) := by
  unfold FiniteDualGreenMatrixValuesR4.linearValueN
  rw [linearLabels_cast F L (Fintype.card_fin n).symm]
  exact FiniteDualGreenGaloisR4.linearValue_galois h hb F L hJordan σ _ g

variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (n : ℕ) (hn : 0 < n) (σ : ℂ ≃ₐ[ℚ] ℂ) (lam : LinearLabels F L n)

/-- Both sides are values of the actual approved irreducible characters. -/
theorem linearCharacter_galois_apply (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    linearCharacter h hb hJordan hGL F L n hn (linearLabels F L n σ lam) g =
      σ (linearCharacter h hb hJordan hGL F L n hn lam g) :=
  linearValueN_galois h hb hJordan F L n σ lam g

theorem linearCharacter_galois :
    (linearCharacter h hb hJordan hGL F L n hn (linearLabels F L n σ lam) :
        (Matrix (Fin n) (Fin n) F)ˣ → ℂ) =
      σ ∘ (linearCharacter h hb hJordan hGL F L n hn lam :
        (Matrix (Fin n) (Fin n) F)ˣ → ℂ) :=
  funext (linearCharacter_galois_apply h hb hJordan F L hGL n hn σ lam)

/-- The coefficient-transformed function has a unique actual Irr realization;
the transformed genuine label constructs it without a Brauer realization input. -/
theorem existsUnique_linearCoefficientCharacter :
    ∃! χ : Irr ((Matrix (Fin n) (Fin n) F)ˣ),
      ∀ g, χ g = σ (linearCharacter h hb hJordan hGL F L n hn lam g) := by
  refine ⟨linearCharacter h hb hJordan hGL F L n hn (linearLabels F L n σ lam),
    linearCharacter_galois_apply h hb hJordan F L hGL n hn σ lam, ?_⟩
  intro χ hχ
  apply Irr.ext
  intro g
  exact (hχ g).trans
    (linearCharacter_galois_apply h hb hJordan F L hGL n hn σ lam g).symm

theorem linearCharacter_degree_galois :
    (linearCharacter h hb hJordan hGL F L n hn (linearLabels F L n σ lam)).degree =
      (linearCharacter h hb hJordan hGL F L n hn lam).degree := by
  have hv := linearCharacter_galois_apply h hb hJordan F L hGL n hn σ lam 1
  simpa only [Irr.apply_one, map_natCast, Nat.cast_inj] using hv

end Linear

section Unitary
variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (n : ℕ) (hn : 0 < n) (σ : ℂ ≃ₐ[ℚ] ℂ) (lam : UnitaryLabels F L n)

theorem unitaryCharacter_galois_apply (g : standardGU F K hquad n) :
    unitaryCharacter h hb hJordan hGU F K L hquad e n hn
        (unitaryLabels F L n σ lam) g =
      σ (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam g) :=
  FiniteDualGreenGaloisR4.unitaryValue_galois h hb F K L hquad e hJordan n σ lam g

theorem unitaryCharacter_galois :
    (unitaryCharacter h hb hJordan hGU F K L hquad e n hn
        (unitaryLabels F L n σ lam) : standardGU F K hquad n → ℂ) =
      σ ∘ (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam :
        standardGU F K hquad n → ℂ) :=
  funext (unitaryCharacter_galois_apply h hb hJordan F K L hquad e hGU n hn σ lam)

theorem existsUnique_unitaryCoefficientCharacter :
    ∃! χ : Irr (standardGU F K hquad n),
      ∀ g, χ g = σ (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam g) := by
  refine ⟨unitaryCharacter h hb hJordan hGU F K L hquad e n hn
    (unitaryLabels F L n σ lam),
    unitaryCharacter_galois_apply h hb hJordan F K L hquad e hGU n hn σ lam, ?_⟩
  intro χ hχ
  apply Irr.ext
  intro g
  exact (hχ g).trans
    (unitaryCharacter_galois_apply h hb hJordan F K L hquad e hGU n hn σ lam g).symm

theorem unitaryCharacter_degree_galois :
    (unitaryCharacter h hb hJordan hGU F K L hquad e n hn
      (unitaryLabels F L n σ lam)).degree =
      (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam).degree := by
  have hv := unitaryCharacter_galois_apply h hb hJordan F K L hquad e hGU n hn σ lam 1
  simpa only [Irr.apply_one, map_natCast, Nat.cast_inj] using hv

end Unitary
end Feit.FullGreenCharacterGaloisR5
