import Feit.G2PrincipalMultiplicityCyclicExtensionR28
import Feit.G2FixedSixCharacterR26

/-! The coefficient response of the SAME chosen normalization for q=3^f.
The cubic root is exactly the lower fixed-six character value. Its quadratic
identity proves the parity split; no desired root ratio is assumed. -/
noncomputable section
namespace Feit.G2PrincipalParityResponseR28
open Feit.G2PrincipalNormalizedMultiplicityR27
open Feit.G2PrincipalIsotypicCorrectionR27
open Feit.G2PrincipalMultiplicityCyclicExtensionR28
open Feit.G2FixedSixCharacterR26 Feit.CyclicAutomorphismAmbient

def negativeThreeRoot : ℂ := 2 * (zeta3 : ℂ) + 1

theorem zeta3_quadratic : (zeta3 : ℂ) ^ 2 + (zeta3 : ℂ) + 1 = 0 := by
  have hm : ((zeta3 : ℂ) - 1) * ((zeta3 : ℂ) ^ 2 + (zeta3 : ℂ) + 1) = 0 := by
    calc
      _ = (zeta3 : ℂ) ^ 3 - 1 := by ring
      _ = 0 := by rw [zeta3_primitive.pow_eq_one]; ring
  exact (mul_eq_zero.mp hm).resolve_left
    (sub_ne_zero.mpr (zeta3_primitive.ne_one (by decide)))

theorem negativeThreeRoot_square : negativeThreeRoot ^ 2 = -3 := by
  calc
    _ = 4 * ((zeta3 : ℂ) ^ 2 + (zeta3 : ℂ) + 1) - 3 := by
      dsimp [negativeThreeRoot]; ring
    _ = -3 := by rw [zeta3_quadratic]; ring

theorem negativeThreeRoot_ne_zero : negativeThreeRoot ≠ 0 := by
  intro h
  have hs := negativeThreeRoot_square
  rw [h] at hs
  norm_num at hs

def modelRoot : ℂ := Complex.I * negativeThreeRoot

theorem modelRoot_square : modelRoot ^ 2 = 3 := by
  rw [modelRoot, mul_pow, Complex.I_sq, negativeThreeRoot_square]
  norm_num

theorem modelRoot_ne_zero : modelRoot ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero negativeThreeRoot_ne_zero

theorem negativeThreeRoot_fixed (σ : ℂ ≃+* ℂ) (hσ : σ (zeta3 : ℂ) = (zeta3 : ℂ)) :
    σ negativeThreeRoot = negativeThreeRoot := by
  simp only [negativeThreeRoot, map_add, map_mul, map_ofNat, hσ, map_one]

theorem modelRoot_ratio (σ : ℂ ≃+* ℂ) (hσ : σ (zeta3 : ℂ) = (zeta3 : ℂ)) :
    σ modelRoot / modelRoot = σ Complex.I / Complex.I := by
  change σ (Complex.I * negativeThreeRoot) / (Complex.I * negativeThreeRoot) = _
  rw [map_mul, negativeThreeRoot_fixed σ hσ]
  apply (div_eq_div_iff (mul_ne_zero Complex.I_ne_zero negativeThreeRoot_ne_zero)
    Complex.I_ne_zero).mpr
  ring

def rootExponent (f : ℕ) (b : Bool) : ℕ := if b then f else f + 1

theorem scalar_power_three (f : ℕ) (b : Bool) :
    scalar ((3 : ℚ) ^ f) b = (3 : ℚ) ^ rootExponent f b := by
  cases b <;> norm_num [scalar, G2PrincipalIsotypicCorrectionR27.epsilon, rootExponent, pow_succ, mul_comm]

theorem chosenRoot_square_power (f : ℕ) (hq : 1 < (3 : ℚ) ^ f) (b : Bool) :
    chosenRoot ((3 : ℚ) ^ f) b ^ 2 = (3 : ℂ) ^ rootExponent f b := by
  rw [chosenRoot_sq _ hq, scalar_power_three, Rat.cast_pow, Rat.cast_ofNat]

theorem chosenRoot_eq_model_or_neg (f : ℕ) (hq : 1 < (3 : ℚ) ^ f) (b : Bool) :
    chosenRoot ((3 : ℚ) ^ f) b = modelRoot ^ rootExponent f b ∨
      chosenRoot ((3 : ℚ) ^ f) b = -(modelRoot ^ rootExponent f b) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [chosenRoot_square_power f hq b, ← pow_mul, mul_comm (rootExponent f b) 2,
    pow_mul, modelRoot_square]

theorem chosenRoot_ratio (f : ℕ) (hq : 1 < (3 : ℚ) ^ f) (b : Bool)
    (σ : ℂ ≃+* ℂ) (hσ : σ (zeta3 : ℂ) = (zeta3 : ℂ)) :
    σ (chosenRoot ((3 : ℚ) ^ f) b) / chosenRoot ((3 : ℚ) ^ f) b =
      (σ Complex.I / Complex.I) ^ rootExponent f b := by
  rcases chosenRoot_eq_model_or_neg f hq b with h | h
  · rw [h, map_pow, ← div_pow, modelRoot_ratio σ hσ]
  · rw [h, map_neg, neg_div_neg_eq, map_pow, ← div_pow, modelRoot_ratio σ hσ]

theorem i_ratio_square (σ : ℂ ≃+* ℂ) : (σ Complex.I / Complex.I) ^ 2 = 1 := by
  have hs : σ Complex.I ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rw [div_pow, hs, div_self (pow_ne_zero _ Complex.I_ne_zero)]

theorem i_ratio_even (σ : ℂ ≃+* ℂ) (f : ℕ) (hf : Even f) :
    (σ Complex.I / Complex.I) ^ f = 1 := by
  obtain ⟨k, hk⟩ := (even_iff_exists_two_mul).mp hf
  rw [hk, pow_mul, i_ratio_square, one_pow]

theorem i_ratio_odd (σ : ℂ ≃+* ℂ) (f : ℕ) (hf : Odd f) :
    (σ Complex.I / Complex.I) ^ f = σ Complex.I / Complex.I := by
  obtain ⟨k, hk⟩ := hf
  rw [hk, pow_succ, pow_mul, i_ratio_square, one_pow, one_mul]

theorem even_f_responses (f : ℕ) (hq : 1 < (3 : ℚ) ^ f) (hf : Even f)
    (σ : ℂ ≃+* ℂ) (hσ : σ (zeta3 : ℂ) = (zeta3 : ℂ)) :
    (σ (chosenRoot ((3 : ℚ) ^ f) true) / chosenRoot ((3 : ℚ) ^ f) true = 1) ∧
    (σ (chosenRoot ((3 : ℚ) ^ f) false) / chosenRoot ((3 : ℚ) ^ f) false =
      σ Complex.I / Complex.I) := by
  simp only [chosenRoot_ratio f hq _ σ hσ, rootExponent, Bool.false_eq_true, ↓reduceIte,
    pow_succ, i_ratio_even σ f hf, one_mul, and_self]

theorem odd_f_responses (f : ℕ) (hq : 1 < (3 : ℚ) ^ f) (hf : Odd f)
    (σ : ℂ ≃+* ℂ) (hσ : σ (zeta3 : ℂ) = (zeta3 : ℂ)) :
    (σ (chosenRoot ((3 : ℚ) ^ f) true) / chosenRoot ((3 : ℚ) ^ f) true =
      σ Complex.I / Complex.I) ∧
    (σ (chosenRoot ((3 : ℚ) ^ f) false) / chosenRoot ((3 : ℚ) ^ f) false = 1) := by
  rw [chosenRoot_ratio f hq true σ hσ, chosenRoot_ratio f hq false σ hσ]
  simp only [rootExponent, Bool.false_eq_true, ↓reduceIte, pow_succ, i_ratio_odd σ f hf]
  exact ⟨trivial, by simpa only [pow_two] using i_ratio_square σ⟩

variable {G : Type*} [Group G] (φ : MulAut G) (f : ℕ)
  (hphi : orderOf φ = 2 * f) (hq : 1 < (3 : ℚ) ^ f)

theorem returnLine_generator_parity (b : Bool) (σ : ℂ ≃+* ℂ)
    (hσ : σ (zeta3 : ℂ) = (zeta3 : ℂ)) :
    (returnLine ((3 : ℚ) ^ f) hq φ f hphi b σ (generator φ) : ℂ) =
      (σ Complex.I / Complex.I) ^ rootExponent f b := by
  rw [returnLine_generator, coefficientRatioUnit_value]
  exact chosenRoot_ratio f hq b σ hσ

end Feit.G2PrincipalParityResponseR28
