import Feit.ConductorWidthUnitaryEtaC
import Feit.ConductorWidthUnitaryKappaFacts

/-! Attach the proved small-character identification to the fixed actual
outer extension, retaining its precise original SU3 restriction. -/

noncomputable section
namespace Feit.ConductorWidthUnitary
open ConductorWidthWeil

variable (q : ℕ) [Fact q.Prime]

theorem eta_degree (hq : Admissible q) : (eta q hq).degree = q * (q - 1) := by
  change Module.finrank ℂ (kappaSpace q hq) = _
  exact kappaSpace_finrank q hq

theorem eta_restriction_small (hq : Admissible q) (s : SU3 q) :
    (eta q hq).character (SemidirectProduct.inl s) = (smallSUCharacter q hq).character s := by
  rw [eta_restriction, kappaRepresentation_character_eq_small q hq]

theorem eta_even_rational (hq : Admissible q) (a : Outer q) (ha : parity q a = 1) :
    ∃ r : ℚ, (eta q hq).character a = (r : ℂ) := by
  have hr : a.right = 1 := ha
  have he : a = SemidirectProduct.inl a.left := by
    apply SemidirectProduct.ext
    · rfl
    · exact hr
  rw [he, eta_restriction_small]
  exact smallSU_rational q hq a.left

end Feit.ConductorWidthUnitary
