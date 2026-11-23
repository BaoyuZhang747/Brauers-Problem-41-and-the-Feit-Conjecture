import Feit.G2OriginalTrivialLowerR28
import Feit.G2PrincipalEvenTwistR28
import Feit.CyclotomicComplexAutomorphismR25

/-! The same original even-f upper and lower have trivial return. The lower
line is chosen once before all coefficient automorphisms. One complex
extension of each prescribed Qab automorphism serves both responses. -/
noncomputable section
namespace Feit.G2OriginalEvenUpperLowerReturnR28
open G2OriginalTrivialLowerR28 CyclicNormCarrier
open G2PrincipalNormalizedMultiplicityR27 G2PrincipalEvenTwistR28
open G2PrincipalHeckeEvaluationR26 G2PrincipalHeckeSwapR26

variable {X : Type*} [Group X] (sigma : X →* X)
  (recognition : EndomorphismFixedPeriodR11.fixed sigma 1 ≃*
    MulAut G2ProjectiveSixModelR26.PSL)
  (f : ℕ) (hf : 0 < f)
  [finiteFixed : Finite (EndomorphismFixedPeriodR11.fixed sigma (2 * f))]

include sigma recognition f hf finiteFixed in
theorem extension_fixes_same_zeta
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfixK : ∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 3 → tau z = z)
    (delta : ℂ ≃+* ℂ)
    (hagree : ∀ z : cyclotomicClosure, delta (z : ℂ) = (tau z : ℂ)) :
    delta (G2FixedSixCharacterR26.zeta3 : ℂ) = (G2FixedSixCharacterR26.zeta3 : ℂ) := by
  let m := lowerEquiv sigma recognition f hf
    (G2OriginalFixedThreeR28.originalEquiv sigma recognition (Multiplicative.ofAdd 1))
  have hm : (beta sigma recognition f hf m : ℂ) = (G2FixedSixCharacterR26.zeta3 : ℂ) := by
    change (beta sigma recognition f hf (lowerEquiv sigma recognition f hf
      (G2OriginalFixedThreeR28.originalEquiv sigma recognition (Multiplicative.ofAdd 1))) : ℂ) = _
    rw [beta_original, G2OriginalFixedThreeR28.originalPsi_generator]
  have hc := congrArg (fun chi : lower sigma recognition f hf →* ℂˣ => (chi m : ℂ))
    (beta_coefficient_fixed sigma recognition f hf tau hfixK)
  calc
    delta (G2FixedSixCharacterR26.zeta3 : ℂ) =
        delta ((LinearCharacterGalois.closure (beta sigma recognition f hf) m :
          cyclotomicClosure) : ℂ) := by rw [LinearCharacterGalois.closure_coe, hm]
    _ = (tau (LinearCharacterGalois.closure (beta sigma recognition f hf) m :
          cyclotomicClosure) : ℂ) := hagree _
    _ = (beta sigma recognition f hf m : ℂ) := hc
    _ = (G2FixedSixCharacterR26.zeta3 : ℂ) := hm

variable (horder : orderOf (EndomorphismFixedPeriodR11.automorphism sigma (2 * f)
    (Nat.mul_pos (by decide) hf)) = 2 * f)
  (heven : Even f) (hq : 1 < (3 : ℚ) ^ f)
  {V : Type*} [AddCommGroup V] [Module ℚ V]
  (rho : Hecke ((3 : ℚ) ^ f) →ₐ[ℚ] Module.End ℚ V)
  (action : Representation ℚ (EndomorphismFixedPeriodR11.fixed sigma (2 * f)) V)
  (haction : ∀ (g : EndomorphismFixedPeriodR11.fixed sigma (2 * f)) (i : Fin 2),
    Commute (action g) (rho (gen ((3 : ℚ) ^ f) i)))
  (Gamma : (Module.End ℚ V)ˣ)
  (hGamma : ∀ i : Fin 2, Gamma.val * rho (gen ((3 : ℚ) ^ f) i) =
    rho (gen ((3 : ℚ) ^ f) i.rev) * Gamma.val)
  (hcov : ∀ g : EndomorphismFixedPeriodR11.fixed sigma (2 * f),
    Gamma.val * action g * Gamma.inv = action
      (EndomorphismFixedPeriodR11.automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf) g))
  (hperiod : Gamma ^ (2 * f) = 1)

theorem exists_same_even_return :
    ∃ Y : carrier (lower sigma recognition f hf) (element sigma recognition f hf) →* ℂˣ,
      (∀ l : G2OriginalFixedThreeR28.lower sigma recognition,
        Y (Subgroup.inclusion (le_carrier (lower sigma recognition f hf)
          (element sigma recognition f hf)) (lowerEquiv sigma recognition f hf l)) =
            G2OriginalFixedThreeR28.originalPsi sigma recognition l) ∧
      (Y (generator (lower sigma recognition f hf) (element sigma recognition f hf)) : ℂ) = 1 ∧
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
        (∀ z : cyclotomicClosure, (z : ℂ) ∈ cyclotomicField 3 → tau z = z) →
        ∃ delta : ℂ ≃+* ℂ,
          (∀ z : cyclotomicClosure, delta (z : ℂ) = (tau z : ℂ)) ∧
          LinearCharacterGalois.coefficient tau Y = Y ∧
          ∀ (g : LangCarrierGeometryR11.Ambient sigma (2 * f) (Nat.mul_pos (by decide) hf))
            (x : ComplexMultiplicitySpace ((3 : ℚ) ^ f) hq rho false),
            coefficientMap ((3 : ℚ) ^ f) hq rho false delta
              (evenExtension (EndomorphismFixedPeriodR11.automorphism sigma (2 * f)
                (Nat.mul_pos (by decide) hf)) f horder heven hq rho action haction
                  Gamma hGamma hcov hperiod g x) =
            evenExtension (EndomorphismFixedPeriodR11.automorphism sigma (2 * f)
              (Nat.mul_pos (by decide) hf)) f horder heven hq rho action haction
                Gamma hGamma hcov hperiod g
                  (coefficientMap ((3 : ℚ) ^ f) hq rho false delta x) := by
  obtain ⟨Y, hY, _⟩ := (same_carrier_line sigma recognition f hf horder).2
  refine ⟨Y, hY.1, hY.2, ?_⟩
  intro tau hfixK
  obtain ⟨delta, hagree⟩ := CyclotomicComplexAutomorphismR25.exists_extension tau
  refine ⟨delta, hagree, same_line_fixed sigma recognition f hf horder Y
    hY.1 hY.2 tau hfixK, ?_⟩
  intro g x
  exact evenExtension_coefficient_fixed
    (EndomorphismFixedPeriodR11.automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))
    f horder heven hq rho action haction Gamma hGamma hcov hperiod delta
    (extension_fixes_same_zeta sigma recognition f hf tau hfixK delta hagree) g x

end Feit.G2OriginalEvenUpperLowerReturnR28
