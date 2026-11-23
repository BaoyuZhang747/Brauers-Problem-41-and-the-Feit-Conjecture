import Feit.G2PrincipalIsotypicCorrectionR27
import Feit.G2PrincipalNormalizedInterchangeR26
import Feit.RationalSquareRootNormalizationR27

/-! One normalized correction on the complexification of the same literal
e00 multiplicity range, fixed before all coefficient automorphisms. Original
group covariance, flag realization and character-extension attachment remain
separate; no group representation is manufactured from the power identity. -/
noncomputable section
namespace Feit.G2PrincipalNormalizedMultiplicityR27
open scoped TensorProduct
open Feit.G2PrincipalBlockMultiplicityR27 Feit.G2PrincipalIsotypicCorrectionR27
open Feit.G2PrincipalHeckeEvaluationR26 Feit.G2PrincipalHeckeSwapR26

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  (q : ℚ) (hq : 1 < q) (ρ : Hecke q →ₐ[ℚ] Module.End ℚ V)
  (Γ : (Module.End ℚ V)ˣ)
  (hΓ : ∀ i : Fin 2, Γ.val * ρ (gen q i) = ρ (gen q i.rev) * Γ.val)

abbrev ComplexMultiplicitySpace (b : Bool) := ℂ ⊗[ℚ] MultiplicitySpace q hq ρ b

def chosenRoot (b : Bool) : ℂ :=
  G2PrincipalNormalizedInterchangeR26.root q (epsilon b)

include hq in
theorem chosenRoot_sq (b : Bool) : chosenRoot q b ^ 2 = (scalar q b : ℂ) :=
  G2PrincipalNormalizedInterchangeR26.root_sq q (epsilon b) (by linarith) (epsilon_sign b)

include hq in
theorem chosenRoot_ne_zero (b : Bool) : chosenRoot q b ≠ 0 :=
  G2PrincipalNormalizedInterchangeR26.root_ne_zero q (epsilon b) (by linarith) (epsilon_sign b)

def normalizedCorrection (b : Bool) :
    (Module.End ℂ (ComplexMultiplicitySpace q hq ρ b))ˣ :=
  RationalSquareRootNormalizationR27.normalizedUnit (MultiplicitySpace q hq ρ b)
    (multiplicityCorrection q hq ρ Γ hΓ b) (chosenRoot q b) (chosenRoot_ne_zero q hq b)

theorem normalizedCorrection_tmul (b : Bool) (z : ℂ) (w : MultiplicitySpace q hq ρ b) :
    (normalizedCorrection q hq ρ Γ hΓ b).val (z ⊗ₜ[ℚ] w) =
      (chosenRoot q b * z) ⊗ₜ[ℚ] (multiplicityCorrection q hq ρ Γ hΓ b).val w := rfl

theorem normalizedCorrection_even_pow (b : Bool) (f : ℕ) (horder : Γ ^ (2 * f) = 1) :
    normalizedCorrection q hq ρ Γ hΓ b ^ (2 * f) = 1 :=
  RationalSquareRootNormalizationR27.normalizedUnit_even_pow
    (MultiplicitySpace q hq ρ b) (multiplicityCorrection q hq ρ Γ hΓ b)
    (scalar q b) (chosenRoot q b) (chosenRoot_ne_zero q hq b) (chosenRoot_sq q hq b) f
    (multiplicityCorrection_even_pow q hq ρ Γ hΓ b f horder)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

def coefficientMap (b : Bool) (σ : ℂ ≃+* ℂ) :
    ComplexMultiplicitySpace q hq ρ b ≃ₛₗ[RingHomClass.toRingHom σ] ComplexMultiplicitySpace q hq ρ b :=
  RationalSquareRootNormalizationR27.coefficientMap (MultiplicitySpace q hq ρ b) σ

theorem coefficientMap_tmul (b : Bool) (σ : ℂ ≃+* ℂ)
    (z : ℂ) (w : MultiplicitySpace q hq ρ b) :
    coefficientMap q hq ρ b σ (z ⊗ₜ[ℚ] w) = σ z ⊗ₜ[ℚ] w := rfl

theorem normalizedCorrection_coefficient_return (b : Bool) (σ : ℂ ≃+* ℂ)
    (x : ComplexMultiplicitySpace q hq ρ b) :
    coefficientMap q hq ρ b σ ((normalizedCorrection q hq ρ Γ hΓ b).val x) =
      (σ (chosenRoot q b) / chosenRoot q b) •
        (normalizedCorrection q hq ρ Γ hΓ b).val (coefficientMap q hq ρ b σ x) :=
  RationalSquareRootNormalizationR27.normalized_coefficient_return
    (MultiplicitySpace q hq ρ b) (multiplicityCorrection q hq ρ Γ hΓ b)
    (chosenRoot q b) (chosenRoot_ne_zero q hq b) σ x

include hq in
theorem coefficient_ratio_square (b : Bool) (σ : ℂ ≃+* ℂ) :
    (σ (chosenRoot q b) / chosenRoot q b) ^ 2 = 1 :=
  RationalSquareRootNormalizationR27.coefficient_ratio_square
    (scalar q b) (chosenRoot q b) (chosenRoot_ne_zero q hq b) (chosenRoot_sq q hq b) σ

include hq in
theorem coefficient_ratio_even_pow (b : Bool) (σ : ℂ ≃+* ℂ) (f : ℕ) :
    (σ (chosenRoot q b) / chosenRoot q b) ^ (2 * f) = 1 :=
  RationalSquareRootNormalizationR27.coefficient_ratio_even_pow
    (scalar q b) (chosenRoot q b) (chosenRoot_ne_zero q hq b) (chosenRoot_sq q hq b) σ f

end Feit.G2PrincipalNormalizedMultiplicityR27
