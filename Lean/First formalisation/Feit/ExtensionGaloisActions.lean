import Feit.LinearCharacterGalois
import Feit.CyclicExtensionCharacters

/-! Actual coefficient permutations of extension characters over a fixed field. -/

noncomputable section
namespace Feit

theorem fixesFieldInCyclotomicClosure_inv {K : IntermediateField ℚ ℂ}
    {σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure}
    (hσ : FixesFieldInCyclotomicClosure K σ) : FixesFieldInCyclotomicClosure K σ⁻¹ := by
  intro x hx
  apply σ.injective
  change σ (σ.symm x) = σ x
  rw [σ.apply_symm_apply, hσ x hx]

namespace Irr

theorem fixes_field_iff_fixes_closureValue {G : Type*} [Group G] [Finite G]
    (χ : Irr G) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    FixesFieldInCyclotomicClosure χ.field σ ↔ ∀ g, σ (χ.closureValue g) = χ.closureValue g := by
  rw [← χ.realization_field]
  exact χ.realization.fixes_field_iff_fixes_closureCharacter σ

end Irr

namespace CharacterExtensions

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal] (θ : Irr N)

@[simp] theorem restriction_closureValue (X : CharacterExtensions N θ) (n : N) :
    X.val.closureValue (n : A) = θ.closureValue n := by
  apply Subtype.ext
  simpa using X.property n

def galois (h : BrauerRealisationInput A)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure θ.field σ)
    (X : CharacterExtensions N θ) : CharacterExtensions N θ :=
  ⟨Irr.galoisConjugate h σ X.val, fun n => by
    rw [Irr.galoisConjugate_apply, restriction_closureValue,
      (θ.fixes_field_iff_fixes_closureValue σ).mp hσ n, Irr.closureValue_coe]⟩

@[simp] theorem galois_val (h : BrauerRealisationInput A)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure θ.field σ) (X : CharacterExtensions N θ) :
    (galois N θ h σ hσ X).val = Irr.galoisConjugate h σ X.val := rfl

@[simp] theorem galois_apply (h : BrauerRealisationInput A)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure θ.field σ) (X : CharacterExtensions N θ) (a : A) :
    galois N θ h σ hσ X a = (σ (X.val.closureValue a) : ℂ) :=
  Irr.galoisConjugate_apply h σ X.val a

def galoisEquiv (h : BrauerRealisationInput A)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure θ.field σ) : Equiv.Perm (CharacterExtensions N θ) where
  toFun := galois N θ h σ hσ
  invFun := galois N θ h σ⁻¹ (fixesFieldInCyclotomicClosure_inv hσ)
  left_inv X := by
    apply Subtype.ext
    change Irr.galoisConjugate h σ⁻¹ (Irr.galoisConjugate h σ X.val) = X.val
    rw [← Irr.galoisConjugate_mul, inv_mul_cancel, Irr.galoisConjugate_one]
  right_inv X := by
    apply Subtype.ext
    change Irr.galoisConjugate h σ (Irr.galoisConjugate h σ⁻¹ X.val) = X.val
    rw [← Irr.galoisConjugate_mul, mul_inv_cancel, Irr.galoisConjugate_one]

theorem galois_smul (h : BrauerRealisationInput A)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure θ.field σ)
    (ℓ : A ⧸ N →* ℂˣ) (X : CharacterExtensions N θ) :
    galois N θ h σ hσ (ℓ • X) =
      LinearCharacterGalois.coefficient σ ℓ • galois N θ h σ hσ X := by
  have hc (a : A) : (ℓ • X).val.closureValue a =
      (LinearCharacterGalois.closure ℓ (QuotientGroup.mk' N a) : cyclotomicClosure) *
        X.val.closureValue a := by
    apply Subtype.ext
    simp only [Irr.closureValue_coe, IntermediateField.coe_mul,
      LinearCharacterGalois.closure_coe]
    exact smul_apply N θ ℓ X a
  apply ext N θ
  intro a
  rw [galois_apply, hc, map_mul]
  rw [smul_apply, LinearCharacterGalois.coefficient_coe, galois_apply]
  rfl

theorem field_le (X : CharacterExtensions N θ) : θ.field ≤ X.val.field := by
  apply characterField_le_iff.mpr
  intro n
  rw [← X.property n]
  exact mem_characterField (X.val : A → ℂ) (n : A)

theorem field_eq_of_all_galois_fixed (h : BrauerRealisationInput A)
    (X : CharacterExtensions N θ)
    (hfixed : ∀ (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (hσ : FixesFieldInCyclotomicClosure θ.field σ), galois N θ h σ hσ X = X) :
    X.val.field = θ.field := by
  have hj : X.val.realization.field = θ.realization.field ⊔ θ.realization.field := by
    apply OrdinaryIrreducibleCharacter.field_compositum_of_relative_fixedness
      θ.realization X.val.realization θ.realization
    · simpa using field_le N θ X
    · intro σ hσ
      have hθ : FixesFieldInCyclotomicClosure θ.field σ := by simpa using hσ
      have hx := congrArg Subtype.val (hfixed σ hθ)
      have hX := (Irr.galoisConjugate_eq_self_iff h σ X.val).mp hx
      exact ⟨fun _ => (X.val.fixes_field_iff_fixes_closureValue σ).mp hX,
        fun _ => (θ.fixes_field_iff_fixes_closureValue σ).mp hθ⟩
  simpa using hj

end CharacterExtensions
end Feit
