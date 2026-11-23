import Feit.G2OriginalOddLangReturnR28
import Feit.G2PrincipalParityResponseR28
import Feit.CyclotomicComplexAutomorphismR25

/-! The original odd G2 lower line uses the ACTUAL upper quotient return.
Its generator value is derived from the chosen-root parity theorem. One
complex extension of each prescribed Qab automorphism serves both sides. -/
noncomputable section
namespace Feit.G2OriginalOddUpperLowerReturnR28
open CyclicNormCarrier G2OriginalOddLangR28 G2OriginalOddLangReturnR28
open G2PrincipalMultiplicityCyclicExtensionR28 G2PrincipalParityResponseR28

variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : EndomorphismFixedPeriodR11.fixed sigma 1 ≃*
    MulAut G2ProjectiveSixModelR26.PSL)
  (f : ℕ) (hf : 0 < f) (a : X)
  (ha : a⁻¹ * sigma^[2 * f] a = (G2OriginalFixedSixR28.originalV sigma recognition : X)⁻¹)
  [finiteFixed : Finite (EndomorphismFixedPeriodR11.fixed sigma (2 * f))]

include sigma recognition f hf a ha finiteFixed in
theorem extension_fixes_same_zeta
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfixK : ∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 3 → tau z = z)
    (delta : ℂ ≃+* ℂ)
    (hagree : ∀ z : cyclotomicClosure, delta (z : ℂ) = (tau z : ℂ)) :
    delta (G2FixedSixCharacterR26.zeta3 : ℂ) = (G2FixedSixCharacterR26.zeta3 : ℂ) := by
  let m := langEquiv sigma recognition f hf a ha (G2OriginalFixedSixR28.originalZ sigma recognition)
  have hm : (beta sigma recognition f hf a ha m : ℂ) = (G2FixedSixCharacterR26.zeta3 : ℂ) := by
    change (beta sigma recognition f hf a ha (langEquiv sigma recognition f hf a ha
      (G2OriginalFixedSixR28.originalZ sigma recognition)) : ℂ) = _
    rw [beta_original, G2OriginalFixedSixR28.originalLambda_z]
  have hc := congrArg (fun chi : langLower sigma recognition f hf a ha →* ℂˣ => (chi m : ℂ))
    (beta_coefficient_fixed sigma recognition f hf a ha tau hfixK)
  calc
    delta (G2FixedSixCharacterR26.zeta3 : ℂ) =
        delta ((LinearCharacterGalois.closure (beta sigma recognition f hf a ha) m :
          cyclotomicClosure) : ℂ) := by rw [LinearCharacterGalois.closure_coe, hm]
    _ = (tau (LinearCharacterGalois.closure (beta sigma recognition f hf a ha) m :
          cyclotomicClosure) : ℂ) := hagree _
    _ = (beta sigma recognition f hf a ha m : ℂ) := hc
    _ = (G2FixedSixCharacterR26.zeta3 : ℂ) := hm

variable (horder : orderOf (EndomorphismFixedPeriodR11.automorphism sigma (2 * f)
    (Nat.mul_pos (by decide) hf)) = 2 * f)
  (hq : 1 < (3 : ℚ) ^ f)
  (Y : carrier (langLower sigma recognition f hf a ha)
    (langElement sigma recognition f hf a ha) →* ℂˣ)
  (hY : ∀ l : G2OriginalFixedSixR28.lower sigma recognition,
    Y (Subgroup.inclusion (le_carrier (langLower sigma recognition f hf a ha)
      (langElement sigma recognition f hf a ha)) (langEquiv sigma recognition f hf a ha l)) =
        G2OriginalFixedSixR28.originalLambda sigma recognition l)
  (hYI : (Y (generator (langLower sigma recognition f hf a ha)
    (langElement sigma recognition f hf a ha)) : ℂ) = Complex.I)

include hY hYI in
theorem same_upper_return (hodd : Odd f)
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfixK : ∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 3 → tau z = z)
    (delta : ℂ ≃+* ℂ)
    (hagree : ∀ z : cyclotomicClosure, delta (z : ℂ) = (tau z : ℂ)) :
    LinearCharacterGalois.coefficient tau Y =
      ((returnLine ((3 : ℚ) ^ f) hq
        (EndomorphismFixedPeriodR11.automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))
        f horder true delta).comp
          ((QuotientGroup.mk' (LangCarrierGeometryR11.normal sigma (2 * f)
            (Nat.mul_pos (by decide) hf))).comp
              (carrier (langLower sigma recognition f hf a ha)
                (langElement sigma recognition f hf a ha)).subtype)) * Y := by
  apply same_line_return sigma recognition f hf a ha horder Y hY hYI tau hfixK delta hagree
  rw [returnLine_generator_parity _ f horder hq true delta
    (extension_fixes_same_zeta sigma recognition f hf a ha tau hfixK delta hagree)]
  change (delta Complex.I / Complex.I) ^ f = delta Complex.I / Complex.I
  exact i_ratio_odd delta f hodd

include hY hYI in
theorem exists_same_upper_return (hodd : Odd f)
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfixK : ∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 3 → tau z = z) :
    ∃ delta : ℂ ≃+* ℂ,
      (∀ z : cyclotomicClosure, delta (z : ℂ) = (tau z : ℂ)) ∧
      LinearCharacterGalois.coefficient tau Y =
        ((returnLine ((3 : ℚ) ^ f) hq
          (EndomorphismFixedPeriodR11.automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))
          f horder true delta).comp
            ((QuotientGroup.mk' (LangCarrierGeometryR11.normal sigma (2 * f)
              (Nat.mul_pos (by decide) hf))).comp
                (carrier (langLower sigma recognition f hf a ha)
                  (langElement sigma recognition f hf a ha)).subtype)) * Y := by
  obtain ⟨delta, hagree⟩ := CyclotomicComplexAutomorphismR25.exists_extension tau
  exact ⟨delta, hagree,
    same_upper_return sigma recognition f hf a ha horder hq Y hY hYI hodd tau hfixK delta hagree⟩

end Feit.G2OriginalOddUpperLowerReturnR28
