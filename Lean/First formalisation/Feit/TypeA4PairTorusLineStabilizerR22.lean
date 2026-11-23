import Feit.TypeA4PairQuarterTurnTorusInversionR22
import Feit.LinearCharacterFifthRealStabilizerR22

/-! Arithmetic coefficient stabilization on the SAME literal matrix-torus
line is exactly pullback by the zeroth or second power of the existing
quarter-turn unit. The original Carter-torus dictionary remains separate. -/

noncomputable section
open scoped Classical
namespace Feit.TypeA4PairTorusLineStabilizerR22

open TypeA4PairIntegralRootMatricesR21 TypeA4PairQuarterTurnUnitR21
open TypeA4PairQuarterTurnTorusInversionR22 PrincipalLineCoefficientTransportR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem even_action_value (j : Fin 2) (x : matrixTorus k) :
    (((inversionAction k) ^ j.val) x).val =
      (quarterTurnUnit k ^ (2 * j.val))⁻¹ * x.val *
        quarterTurnUnit k ^ (2 * j.val) := by
  fin_cases j
  · change x.val = (1 : (Matrix Index Index k)ˣ)⁻¹ * x.val * 1
    simp only [inv_one, one_mul, mul_one]
  · change (inversionAction k x).val =
      (quarterTurnUnit k ^ 2)⁻¹ * x.val * quarterTurnUnit k ^ 2
    change (quarterTurnUnit k ^ 2)⁻¹ * x.val *
      ((quarterTurnUnit k ^ 2)⁻¹)⁻¹ = _
    rw [inv_inv]

theorem fixes_sqrt_field_iff_even_quarter_turn [Finite k]
    (lam : matrixTorus k →* ℂˣ) (horder : orderOf lam = 5) (σ : ℂ ≃+* ℂ) :
    (∀ x ∈ IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℂ)}, σ x = x) ↔
      ∃ j : Fin 2,
        coefficientLine lam σ = lam.comp ((inversionAction k) ^ j.val).toMonoidHom := by
  rw [LinearCharacterFifthRealStabilizerR22.fixes_sqrt_field_iff_line_or_inverse
    lam horder σ]
  constructor
  · rintro (h | h)
    · refine ⟨0, h.trans ?_⟩
      apply MonoidHom.ext
      intro x
      rfl
    · refine ⟨1, h.trans ?_⟩
      simpa only [Fin.val_one, pow_one] using (line_pullback_inverse k lam).symm
  · rintro ⟨j, hj⟩
    fin_cases j
    · left
      exact hj.trans (by apply MonoidHom.ext; intro x; rfl)
    · right
      simpa only [Fin.val_one, pow_one, line_pullback_inverse] using hj

end Feit.TypeA4PairTorusLineStabilizerR22
