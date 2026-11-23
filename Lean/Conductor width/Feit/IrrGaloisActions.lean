import Feit.CyclotomicGaloisIrreducibility
import Feit.GaloisCompositum
import Feit.OrdinaryTwistDeterminant
import Feit.CharacterTransport

/-!
# Coefficient and domain actions on actual irreducible characters

The carrier consists of actual trace functions. The only external input is
the explicitly supplied published cyclotomic realization theorem. Action laws
and commutation are proved on literal character values, independently of the
chosen matrix realizations. These operations will act on extension fibers.
-/

noncomputable section
open scoped IsMulCommutative
namespace Feit
namespace Irr

variable {G : Type*} [Group G] [Finite G]

def closureValue (χ : Irr G) (g : G) : cyclotomicClosure :=
  χ.realization.closureCharacter g

@[simp] theorem closureValue_coe (χ : Irr G) (g : G) :
    (χ.closureValue g : ℂ) = χ g := by
  exact congrFun χ.realization_character g

def galoisConjugate (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (χ : Irr G) : Irr G :=
  ofOrdinary (χ.realization.coefficientConjugate h σ)

@[simp] theorem galoisConjugate_apply (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (χ : Irr G) (g : G) :
    galoisConjugate h σ χ g = (σ (χ.closureValue g) : ℂ) := by
  change (χ.realization.coefficientConjugate h σ).character g = _
  rw [OrdinaryIrreducibleCharacter.coefficientConjugate_character]
  congr 2
  apply Subtype.ext
  exact (h.realise χ.realization).affords g

@[simp] theorem closureValue_galoisConjugate (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (χ : Irr G) (g : G) :
    (galoisConjugate h σ χ).closureValue g = σ (χ.closureValue g) := by
  apply Subtype.ext
  simp

@[simp] theorem galoisConjugate_one (h : BrauerRealisationInput G) (χ : Irr G) :
    galoisConjugate h 1 χ = χ := by ext g; simp

theorem galoisConjugate_mul (h : BrauerRealisationInput G)
    (σ τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (χ : Irr G) :
    galoisConjugate h (σ * τ) χ = galoisConjugate h σ (galoisConjugate h τ χ) := by
  ext g
  simp [AlgEquiv.mul_apply]

def galoisEquiv (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : Equiv.Perm (Irr G) where
  toFun := galoisConjugate h σ
  invFun := galoisConjugate h σ⁻¹
  left_inv χ := by rw [← galoisConjugate_mul, inv_mul_cancel, galoisConjugate_one]
  right_inv χ := by rw [← galoisConjugate_mul, mul_inv_cancel, galoisConjugate_one]

def domainConjugate (e : MulAut G) (χ : Irr G) : Irr G :=
  ofOrdinary (χ.realization.pullbackOfEquiv e)

@[simp] theorem domainConjugate_apply (e : MulAut G) (χ : Irr G) (g : G) :
    domainConjugate e χ g = χ (e g) := by
  exact congrFun χ.realization_character (e g)

@[simp] theorem closureValue_domainConjugate (e : MulAut G) (χ : Irr G) (g : G) :
    (domainConjugate e χ).closureValue g = χ.closureValue (e g) := by
  apply Subtype.ext
  simp

theorem galoisConjugate_domainConjugate (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (e : MulAut G) (χ : Irr G) :
    galoisConjugate h σ (domainConjugate e χ) =
      domainConjugate e (galoisConjugate h σ χ) := by ext g; simp

theorem galoisConjugate_commute (h : BrauerRealisationInput G)
    (σ τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    Function.Commute (galoisConjugate h σ) (galoisConjugate h τ) := by
  intro χ
  rw [← galoisConjugate_mul, ← galoisConjugate_mul, mul_comm σ τ]

theorem galoisConjugate_eq_self_iff (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (χ : Irr G) :
    galoisConjugate h σ χ = χ ↔ FixesFieldInCyclotomicClosure χ.field σ := by
  rw [← χ.realization_field, χ.realization.fixes_field_iff_fixes_closureCharacter]
  constructor
  · intro heq g
    have hv := congrArg (fun ψ : Irr G => ψ.closureValue g) heq
    rw [closureValue_galoisConjugate] at hv
    exact hv
  · intro hv
    ext g
    simpa [closureValue] using congrArg (fun z : cyclotomicClosure => (z : ℂ)) (hv g)

end Irr
end Feit
