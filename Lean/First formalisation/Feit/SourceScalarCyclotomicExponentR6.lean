import Feit.CyclotomicClosureFiniteRootActionR6

/-! The prescribed exponent acts on the literal original psi-image in Qab.
Membership in cyclotomicClosure follows from the source convention itself,
independently of any chosen torus level. A prescribed exponent need only
describe the automorphism on that original value; no action on the entire
factorial torus and no complex-automorphism extension is required. -/

noncomputable section
namespace Feit.SourceScalarCyclotomicExponentR6
open FiniteTorusCharacterFourierR3 SourceScalarGaloisPowerR5
open CyclotomicClosureFiniteRootActionR6

variable (L : Type*) [Field L] (p : ℕ)
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

def psiValue (x : Lˣ) : cyclotomicClosure :=
  ⟨((ψ x).val : ℂ), by
    obtain ⟨N, hN, _, hpow⟩ := (ψ x).property
    apply cyclotomicField_le_closure hN
    apply mem_cyclotomicField_of_pow_eq_one
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg Units.val hpow⟩

@[simp] theorem psiValue_coe (x : Lˣ) :
    (psiValue L p ψ x : ℂ) = ((ψ x).val : ℂ) := rfl

@[simp] theorem psiValue_one : psiValue L p ψ 1 = 1 := by
  apply Subtype.ext
  simp only [psiValue_coe, map_one, Subgroup.coe_one, Units.val_one,
    OneMemClass.coe_one]

@[simp] theorem psiValue_pow (x : Lˣ) (u : ℕ) :
    psiValue L p ψ (x ^ u) = psiValue L p ψ x ^ u := by
  apply Subtype.ext
  simp only [psiValue_coe, map_pow, Subgroup.coe_pow, Units.val_pow_eq_pow_val,
    IntermediateField.coe_pow]

variable (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : (Q : L) = 0) (d : ℕ) (hd : 0 < d)

include hφ

theorem psiValue_pow_order (x : fixedTorus φ d) :
    psiValue L p ψ x.val ^ (Q ^ d - 1).natAbs = 1 := by
  have hx := congrArg Subtype.val (fixedTorus_pow_order L φ Q hφ d x)
  have he := congrArg (psiValue L p ψ) hx
  simpa only [Subgroup.coe_pow, Subgroup.coe_one, psiValue_pow, psiValue_one] using he

theorem exponent_psi (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (x : fixedTorus φ d) :
    τ (psiValue L p ψ x.val) = psiValue L p ψ x.val ^
      exponent (Q ^ d - 1).natAbs (SourceScalarTorusConventionR4.order_pos L Q hQ d hd) τ :=
  exponent_apply _ (SourceScalarTorusConventionR4.order_pos L Q hQ d hd) τ _
    (psiValue_pow_order L p ψ φ Q hφ d x)

theorem point_power_eq_of_psi_action
    (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (x : fixedTorus φ d) (u : ℕ)
    (hu : (τ (psiValue L p ψ x.val) : ℂ) = ((ψ x.val).val : ℂ) ^ u) :
    x.val ^ exponent (Q ^ d - 1).natAbs
      (SourceScalarTorusConventionR4.order_pos L Q hQ d hd) τ = x.val ^ u := by
  have he := congrArg (fun z : cyclotomicClosure => (z : ℂ))
    (exponent_psi L p ψ φ Q hφ hQ d hd τ x)
  have he' := he.symm.trans hu
  apply ψ.injective
  apply Subtype.ext
  apply Units.ext
  simpa only [IntermediateField.coe_pow, psiValue_coe, map_pow,
    Subgroup.coe_pow, Units.val_pow_eq_pow_val] using he'

end Feit.SourceScalarCyclotomicExponentR6
