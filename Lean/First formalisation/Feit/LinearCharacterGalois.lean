import Feit.IrrGaloisActions
import Feit.CyclotomicConjugation
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-! Coefficient actions on actual finite-group linear characters and scalar twists. -/

noncomputable section
namespace Feit
namespace LinearCharacterGalois

variable {G : Type*} [Group G] [Finite G]

def closure (ℓ : G →* ℂˣ) : G →* cyclotomicClosureˣ where
  toFun g := Units.mk0 ((OrdinaryIrreducibleCharacter.ofLinearCharacter ℓ).closureCharacter g)
    (by
      intro hz
      have h := congrArg (fun z : cyclotomicClosure => (z : ℂ)) hz
      simpa using h)
  map_one' := by apply Units.ext; apply Subtype.ext; simp
  map_mul' g k := by apply Units.ext; apply Subtype.ext; simp

@[simp] theorem closure_coe (ℓ : G →* ℂˣ) (g : G) :
    (((closure ℓ g : cyclotomicClosureˣ) : cyclotomicClosure) : ℂ) = (ℓ g : ℂ) := by
  simp [closure]

def coefficient (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ℓ : G →* ℂˣ) : G →* ℂˣ :=
  (Units.map cyclotomicClosure.subtype.toMonoidHom).comp
    ((Units.map σ.toMonoidHom).comp (closure ℓ))

@[simp] theorem coefficient_coe (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ℓ : G →* ℂˣ) (g : G) :
    (coefficient σ ℓ g : ℂ) = (σ (closure ℓ g : cyclotomicClosure) : ℂ) := rfl

@[simp] theorem closure_coefficient (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ℓ : G →* ℂˣ) (g : G) :
    (closure (coefficient σ ℓ) g : cyclotomicClosure) = σ (closure ℓ g : cyclotomicClosure) := by
  apply Subtype.ext
  simp

@[simp] theorem coefficient_one (ℓ : G →* ℂˣ) : coefficient 1 ℓ = ℓ := by
  ext g
  simp

theorem coefficient_mul (σ τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ℓ : G →* ℂˣ) : coefficient (σ * τ) ℓ = coefficient σ (coefficient τ ℓ) := by
  ext g
  simp [AlgEquiv.mul_apply]

theorem coefficient_line_mul (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ℓ t : G →* ℂˣ) : coefficient σ (ℓ * t) = coefficient σ ℓ * coefficient σ t := by
  have hc (g : G) : (closure (ℓ * t) g : cyclotomicClosure) =
      (closure ℓ g : cyclotomicClosure) * (closure t g : cyclotomicClosure) := by
    apply Subtype.ext
    simp
  ext g
  simp [hc]

def coefficientAut (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : MulAut (G →* ℂˣ) where
  toFun := coefficient σ
  invFun := coefficient σ⁻¹
  left_inv ℓ := by rw [← coefficient_mul, inv_mul_cancel, coefficient_one]
  right_inv ℓ := by rw [← coefficient_mul, mul_inv_cancel, coefficient_one]
  map_mul' := coefficient_line_mul σ

def coefficientAction : (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) →* MulAut (G →* ℂˣ) where
  toFun := coefficientAut
  map_one' := by ext ℓ g; simp [coefficientAut]
  map_mul' σ τ := by
    apply MulEquiv.ext
    intro ℓ
    exact coefficient_mul σ τ ℓ

theorem conjugation_eq_inv (ℓ : G →* ℂˣ) : coefficient closureConjugation ℓ = ℓ⁻¹ := by
  ext g
  rw [coefficient_coe, closureConjugation_coe, closure_coe]
  simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  have hn : ‖(ℓ g : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (linearCharacter_value_pow_imageOrder ℓ g) (linearCharacter_imageOrder_pos ℓ).ne'
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
  simp

theorem closureValue_twist (χ : Irr G) (ℓ : G →* ℂˣ) (g : G) :
    (χ.twist ℓ).closureValue g = (closure ℓ g : cyclotomicClosure) * χ.closureValue g := by
  apply Subtype.ext
  simp

theorem galoisConjugate_twist (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (χ : Irr G) (ℓ : G →* ℂˣ) :
    Irr.galoisConjugate h σ (χ.twist ℓ) =
      (Irr.galoisConjugate h σ χ).twist (coefficient σ ℓ) := by
  ext g
  simp [closureValue_twist]

theorem domainConjugate_twist (e : MulAut G) (χ : Irr G) (ℓ : G →* ℂˣ) :
    Irr.domainConjugate e (χ.twist ℓ) =
      (Irr.domainConjugate e χ).twist (ℓ.comp e.toMonoidHom) := by
  ext g
  simp

end LinearCharacterGalois
end Feit
