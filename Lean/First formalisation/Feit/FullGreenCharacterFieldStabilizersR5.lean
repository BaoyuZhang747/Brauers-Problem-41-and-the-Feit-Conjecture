import Feit.FullGreenCharacterFieldsR5
import Feit.FullGreenCharacterGaloisR5

/-! Exact pointwise field-fixing criteria for the actual full-dual characters.
The proved formula covariance identifies the field fixer with equality of the
two actual Irr functions. A fixed genuine label therefore fixes the field.

The converse is deliberately stated as equality of actual characters, without
replacing it by equality of labels: that stronger conclusion needs parameter
injectivity, which is not an assumption or conclusion here. No source fixed-psi
identification or individual constituent field is supplied. All inherited full
Green, Hall--Littlewood and nilpotent Jordan inputs remain explicit. -/

noncomputable section
namespace Feit.FullGreenCharacterFieldStabilizersR5
open FullGreenCharacterFormulaInputR4 FullGreenFormulaCharactersR4
open FullGreenCharacterFieldsR5 FullGreenCharacterGaloisR5
open FiniteTorusDualLabelsR3 FiniteTorusGaloisLabelsR4
open FiniteTorusCharacterFourierR3 FiniteScalarFrobeniusOrbitsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (hn : 0 < n) (lam : LinearLabels F L n) (σ : ℂ ≃ₐ[ℚ] ℂ)

/-- This is a necessary and sufficient criterion involving the actual Irrs,
and does not assume injectivity of the genuine-label parametrization. -/
theorem linearCharacter_fixes_field_iff :
    (∀ z ∈ (linearCharacter h hb hJordan hGL F L n hn lam).field, σ z = z) ↔
      linearCharacter h hb hJordan hGL F L n hn (linearLabels F L n σ lam) =
        linearCharacter h hb hJordan hGL F L n hn lam := by
  rw [Irr.field, fixes_characterField_iff, Irr.eq_iff]
  constructor
  · intro hf g
    rw [linearCharacter_galois_apply]
    exact hf g
  · intro he g
    rw [← linearCharacter_galois_apply h hb hJordan F L hGL n hn σ lam g]
    exact he g

theorem linearCharacter_mem_fixingSubgroup_iff :
    σ ∈ (linearCharacter h hb hJordan hGL F L n hn lam).field.fixingSubgroup ↔
      linearCharacter h hb hJordan hGL F L n hn (linearLabels F L n σ lam) =
        linearCharacter h hb hJordan hGL F L n hn lam := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact linearCharacter_fixes_field_iff h hb hJordan hGL F L n hn lam σ

theorem linearCharacter_fixes_field_of_label_fixed
    (hlabel : linearLabels F L n σ lam = lam) :
    ∀ z ∈ (linearCharacter h hb hJordan hGL F L n hn lam).field, σ z = z :=
  (linearCharacter_fixes_field_iff h hb hJordan hGL F L n hn lam σ).mpr
    (congrArg (linearCharacter h hb hJordan hGL F L n hn) hlabel)

theorem linearCharacter_fixes_field_of_cyclotomic_fixed
    (hσ : ∀ z ∈ cyclotomicField
      (Nat.card (fixedTorus (scalarFrobenius F L) (commonLevel n))), σ z = z) :
    ∀ z ∈ (linearCharacter h hb hJordan hGL F L n hn lam).field, σ z = z := by
  intro z hz
  exact hσ z
    (FullGreenCharacterFieldsR5.linearCharacter_field_le_cyclotomic
      h hb hJordan hGL F L n hn lam hz)
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (n : ℕ) (hn : 0 < n) (lam : UnitaryLabels F L n) (σ : ℂ ≃ₐ[ℚ] ℂ)

theorem unitaryCharacter_fixes_field_iff :
    (∀ z ∈ (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam).field,
      σ z = z) ↔
      unitaryCharacter h hb hJordan hGU F K L hquad e n hn
          (unitaryLabels F L n σ lam) =
        unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam := by
  rw [Irr.field, fixes_characterField_iff, Irr.eq_iff]
  constructor
  · intro hf g
    rw [unitaryCharacter_galois_apply]
    exact hf g
  · intro he g
    rw [← unitaryCharacter_galois_apply h hb hJordan F K L hquad e hGU n hn σ lam g]
    exact he g

theorem unitaryCharacter_mem_fixingSubgroup_iff :
    σ ∈ (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam).field.fixingSubgroup ↔
      unitaryCharacter h hb hJordan hGU F K L hquad e n hn
          (unitaryLabels F L n σ lam) =
        unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact unitaryCharacter_fixes_field_iff h hb hJordan hGU F K L hquad e n hn lam σ

theorem unitaryCharacter_fixes_field_of_label_fixed
    (hlabel : unitaryLabels F L n σ lam = lam) :
    ∀ z ∈ (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam).field,
      σ z = z :=
  (unitaryCharacter_fixes_field_iff h hb hJordan hGU F K L hquad e n hn lam σ).mpr
    (congrArg (unitaryCharacter h hb hJordan hGU F K L hquad e n hn) hlabel)

theorem unitaryCharacter_fixes_field_of_cyclotomic_fixed
    (hσ : ∀ z ∈ cyclotomicField
      (Nat.card (fixedTorus (inverseFrobenius F L) (commonLevel n))), σ z = z) :
    ∀ z ∈ (unitaryCharacter h hb hJordan hGU F K L hquad e n hn lam).field,
      σ z = z := by
  intro z hz
  exact hσ z
    (FullGreenCharacterFieldsR5.unitaryCharacter_field_le_cyclotomic
      h hb hJordan hGU F K L hquad e n hn lam hz)
end Unitary

end Feit.FullGreenCharacterFieldStabilizersR5
