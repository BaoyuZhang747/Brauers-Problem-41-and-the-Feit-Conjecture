import Feit.FiniteCyclotomicRealisation
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.Normal.Defs

/-! Restrict a complex automorphism to the same finite cyclotomic coefficient
field. Normality is already proved for that actual realization. -/

noncomputable section

namespace Feit.FiniteCyclotomicComplexRestrictionR20

variable {G : Type*} [Group G] [Finite G]
  {χ : OrdinaryIrreducibleCharacter G} (R : FiniteCyclotomicRealisation χ)

def restriction (σ : ℂ ≃+* ℂ) : R.field ≃+* R.field :=
  (σ.toRatAlgEquiv.restrictNormal R.field).toRingEquiv

theorem compatible (σ : ℂ ≃+* ℂ) (x : R.field) :
    σ (algebraMap R.field ℂ x) =
      algebraMap R.field ℂ (restriction R σ x) := by
  exact (AlgEquiv.restrictNormal_commutes σ.toRatAlgEquiv R.field x).symm

theorem fixes_subfield (σ : ℂ ≃+* ℂ) (L : IntermediateField ℚ ℂ)
    (hσ : ∀ z : ℂ, z ∈ L → σ z = z) :
    ∀ x : R.field, (x : ℂ) ∈ L → restriction R σ x = x := by
  intro x hx
  apply (algebraMap R.field ℂ).injective
  calc
    algebraMap R.field ℂ (restriction R σ x) =
        σ (algebraMap R.field ℂ x) := (compatible R σ x).symm
    _ = algebraMap R.field ℂ x := hσ _ hx

theorem exists_compatible_restriction (σ : ℂ ≃+* ℂ)
    (L : IntermediateField ℚ ℂ)
    (hσ : ∀ z : ℂ, z ∈ L → σ z = z) :
    ∃ γ : R.field ≃+* R.field,
      (∀ x : R.field, (x : ℂ) ∈ L → γ x = x) ∧
      ∀ x : R.field,
        σ (algebraMap R.field ℂ x) = algebraMap R.field ℂ (γ x) :=
  ⟨restriction R σ, fixes_subfield R σ L hσ, compatible R σ⟩

end Feit.FiniteCyclotomicComplexRestrictionR20
