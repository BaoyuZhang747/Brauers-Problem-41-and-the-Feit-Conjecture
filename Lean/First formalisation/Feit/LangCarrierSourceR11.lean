import Feit.LangCarrierGeometryR11
import Feit.LangCarrierCharacterR11

/-! The character conclusion of exc:lang-carrier on the actual subgroup
constructed from the SAME Lang witness. General Lang existence and finiteness
of its fixed group remain explicit; no character extension is assumed. -/
noncomputable section
namespace Feit.LangCarrierSourceR11
open LangCarrierGeometryR11

variable {X : Type*} [Group X] (sigma : X →* X) (r : ℕ) (hr : 0 < r)
    [Finite (EndomorphismFixedPeriodR11.fixed sigma r)]
    (L0 : Subgroup X) [IsMulCommutative L0]
    (hL0 : ∀ l : L0, sigma l.val = l.val) (n : L0) (a : X)
    (hLang : a⁻¹ * sigma^[r] a = (n.val)⁻¹)
    (horder : orderOf (EndomorphismFixedPeriodR11.automorphism sigma r hr) = r)

include horder in
/-- The actual carrier intersects the embedded fixed group in the actual
conjugate of L0, and has the unique prescribed original line, including r=1. -/
theorem source_carrier (lambda0 : L0 →* ℂˣ) (alpha : ℂ)
    (halpha : alpha ^ r = (lambda0 n : ℂ)) :
    (CyclicNormCarrier.carrier (lower sigma r hr L0 hL0 n a hLang)
        (element sigma r hr L0 hL0 n a hLang) ⊓ normal sigma r hr =
      lower sigma r hr L0 hL0 n a hLang) ∧
    ∃! Y : CyclicNormCarrier.carrier (lower sigma r hr L0 hL0 n a hLang)
        (element sigma r hr L0 hL0 n a hLang) →* ℂˣ,
      (∀ l : L0, Y (Subgroup.inclusion
        (CyclicNormCarrier.le_carrier (lower sigma r hr L0 hL0 n a hLang)
          (element sigma r hr L0 hL0 n a hLang))
        (lowerEquiv sigma r hr L0 hL0 n a hLang l)) = lambda0 l) ∧
      (Y (CyclicNormCarrier.generator (lower sigma r hr L0 hL0 n a hLang)
        (element sigma r hr L0 hL0 n a hLang)) : ℂ) = alpha := by
  refine ⟨carrier_intersection sigma r hr L0 hL0 n a hLang horder, ?_⟩
  exact LangCarrierCharacterR11.existsUnique_line
    (normal sigma r hr) (lower sigma r hr L0 hL0 n a hLang)
    (element sigma r hr L0 hL0 n a hLang)
    (lower_le_normal sigma r hr L0 hL0 n a hLang)
    (element_centralizes sigma r hr L0 hL0 n a hLang)
    r (element_period sigma r hr L0 hL0 n a hLang horder)
    (lowerEquiv sigma r hr L0 hL0 n a hLang) n
    (element_power sigma r hr L0 hL0 n a hLang) lambda0 alpha halpha

end Feit.LangCarrierSourceR11
