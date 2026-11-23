import Feit.G2OriginalOddLangR28

/-! Properness of the same original odd-f Lang lower carrier. Only the
precise original untwisted G2(3^f) order formula is supplied as the independent
Malle--Testerman Table 24.1 input; subgroup properness is derived. -/
noncomputable section
namespace Feit.G2OriginalLangPropernessR28
open G2OriginalOddLangR28

theorem order_polynomial_large (f : ℕ) (hf : 0 < f) :
    6 < (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1) := by
  have hq : 3 ≤ 3 ^ f := le_self_pow₀ (by decide) hf.ne'
  have hq2 : 9 ≤ (3 ^ f) ^ 2 := by simpa using pow_le_pow_left' hq 2
  have hq6 : 729 ≤ (3 ^ f) ^ 6 := by simpa using pow_le_pow_left' hq 6
  have h2 : 8 ≤ (3 ^ f) ^ 2 - 1 := by omega
  have h6 : 728 ≤ (3 ^ f) ^ 6 - 1 := by omega
  have hm := Nat.mul_le_mul (Nat.mul_le_mul hq6 h2) h6
  omega

attribute [local instance] G2OriginalFixedSixR28.lower_commutative
variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : EndomorphismFixedPeriodR11.fixed sigma 1 ≃*
    MulAut G2ProjectiveSixModelR26.PSL)
  (f : ℕ) (hf : 0 < f) (a : X)
  (ha : a⁻¹ * sigma^[2 * f] a = (G2OriginalFixedSixR28.originalV sigma recognition : X)⁻¹)
  (hcard : Nat.card (EndomorphismFixedPeriodR11.fixed sigma (2 * f)) =
    (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))

include hcard in
theorem lower_lt_normal : langLower sigma recognition f hf a ha <
    LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf) := by
  refine lt_iff_le_and_ne.mpr ⟨LangCarrierGeometryR11.lower_le_normal _ _ _ _ _ _ _ _, ?_⟩
  intro he
  have hcM := langLower_card sigma recognition f hf a ha
  have hcN : Nat.card (LangCarrierGeometryR11.normal sigma (2 * f) (Nat.mul_pos (by decide) hf)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1) :=
    (Nat.card_congr (CyclicAutomorphismAmbient.normalEquiv
      (EndomorphismFixedPeriodR11.automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))).toEquiv).symm.trans hcard
  rw [he, hcN] at hcM
  have hgt := order_polynomial_large f hf
  omega

include hcard in
theorem carrier_lt_top [Finite (EndomorphismFixedPeriodR11.fixed sigma (2 * f))]
    (hodd : Odd f)
    (horder : orderOf (EndomorphismFixedPeriodR11.automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) = 2 * f) :
    CyclicNormCarrier.carrier (langLower sigma recognition f hf a ha)
      (langElement sigma recognition f hf a ha) < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro htop
  have hi := (same_carrier_line sigma recognition f hf a ha hodd horder).1
  rw [htop, top_inf_eq] at hi
  exact (ne_of_lt (lower_lt_normal sigma recognition f hf a ha hcard)) hi.symm

end Feit.G2OriginalLangPropernessR28
