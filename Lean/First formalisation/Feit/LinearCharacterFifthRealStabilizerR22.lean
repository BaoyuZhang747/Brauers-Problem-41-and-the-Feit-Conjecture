import Feit.LinearCharacterFifthRealFieldR22
import Feit.PrincipalLineCoefficientTransportR21

/-! Fixing the literal quadratic trace field is equivalent to one global
coefficient choice: the SAME original order-five line or its inverse.
The sign is derived from one primitive value of that line. -/

noncomputable section
namespace Feit.LinearCharacterFifthRealStabilizerR22

open PrincipalLineCoefficientTransportR21

variable {G : Type*} [Group G] [Finite G]

theorem trace_fixed_iff_line_or_inverse (lam : G →* ℂˣ)
    (horder : orderOf lam = 5) (σ : ℂ ≃+* ℂ) :
    (∀ g, σ ((lam g : ℂ) + (lam g : ℂ)⁻¹) =
      (lam g : ℂ) + (lam g : ℂ)⁻¹) ↔
    coefficientLine lam σ = lam ∨ coefficientLine lam σ = lam⁻¹ := by
  constructor
  · intro htrace
    obtain ⟨g, hg⟩ := LinearCharacterFifthFieldR21.exists_primitive_value lam horder
    have hroot : σ (lam g : ℂ) = (lam g : ℂ) ∨
        σ (lam g : ℂ) = (lam g : ℂ)⁻¹ := by
      let x : ℂ := (lam g : ℂ)
      let y : ℂ := σ x
      have hx : x ≠ 0 := Units.ne_zero (lam g)
      have hy : y ≠ 0 := (map_ne_zero σ).mpr hx
      have heq : y + y⁻¹ = x + x⁻¹ := by
        simpa only [map_add, map_inv₀] using htrace g
      have hprod : (y - x) * (y - x⁻¹) = 0 := by
        have hxinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
        have hyinv : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
        linear_combination y * heq - hyinv + hxinv
      exact (mul_eq_zero.mp hprod).imp sub_eq_zero.mp sub_eq_zero.mp
    have hpower (x : G) : (lam x : ℂ) ^ 5 = 1 := by
      simpa only [LinearCharacterFifthFieldR21.image_card_eq_five lam horder] using
        linearCharacter_value_pow_imageOrder lam x
    rcases hroot with hroot | hroot
    · left
      apply MonoidHom.ext
      intro x
      apply Units.ext
      change σ (lam x : ℂ) = (lam x : ℂ)
      obtain ⟨m, _, hm⟩ := hg.eq_pow_of_pow_eq_one (hpower x)
      rw [← hm, map_pow, hroot]
    · right
      apply MonoidHom.ext
      intro x
      apply Units.ext
      rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
      change σ (lam x : ℂ) = (lam x : ℂ)⁻¹
      obtain ⟨m, _, hm⟩ := hg.eq_pow_of_pow_eq_one (hpower x)
      rw [← hm, map_pow, hroot, inv_pow]
  · intro hline g
    rcases hline with hline | hline
    · have hvalue := congrArg (fun f : G →* ℂˣ => (f g : ℂ)) hline
      change σ (lam g : ℂ) = (lam g : ℂ) at hvalue
      rw [map_add, map_inv₀, hvalue]
    · have hvalue := congrArg (fun f : G →* ℂˣ => (f g : ℂ)) hline
      rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val] at hvalue
      change σ (lam g : ℂ) = (lam g : ℂ)⁻¹ at hvalue
      rw [map_add, map_inv₀, hvalue, inv_inv, add_comm]

theorem fixes_sqrt_field_iff_line_or_inverse (lam : G →* ℂˣ)
    (horder : orderOf lam = 5) (σ : ℂ ≃+* ℂ) :
    (∀ x ∈ IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℂ)}, σ x = x) ↔
      coefficientLine lam σ = lam ∨ coefficientLine lam σ = lam⁻¹ := by
  rw [← LinearCharacterFifthRealFieldR22.trace_field_eq_sqrt lam horder]
  change (∀ x ∈ characterField (fun g => (lam g : ℂ) + (lam g : ℂ)⁻¹),
    σ.toRatAlgEquiv x = x) ↔ _
  rw [fixes_characterField_iff]
  exact trace_fixed_iff_line_or_inverse lam horder σ

end Feit.LinearCharacterFifthRealStabilizerR22
