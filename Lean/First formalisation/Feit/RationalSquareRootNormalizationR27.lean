import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Complex.Basic

/-! Normalize one rational operator on its literal complexification. The
coefficient semilinear map is constructed on tensors; no basis, finite
dimension, prescribed return, or original group action is assumed. -/
noncomputable section
namespace Feit.RationalSquareRootNormalizationR27
open scoped TensorProduct

variable (M : Type*) [AddCommGroup M] [Module ℚ M]

abbrev Complexification := ℂ ⊗[ℚ] M

def rationalCoefficient (σ : ℂ ≃+* ℂ) : ℂ ≃ₗ[ℚ] ℂ where
  toFun := σ
  invFun := σ.symm
  left_inv := σ.symm_apply_apply
  right_inv := σ.apply_symm_apply
  map_add' := σ.map_add
  map_smul' q z := by simp [Algebra.smul_def]

def coefficientLinear (σ : ℂ ≃+* ℂ) :
    Complexification M ≃ₗ[ℚ] Complexification M :=
  TensorProduct.congr (rationalCoefficient σ) (LinearEquiv.refl ℚ M)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

def coefficientMap (σ : ℂ ≃+* ℂ) :
    Complexification M ≃ₛₗ[RingHomClass.toRingHom σ] Complexification M where
  toFun := coefficientLinear M σ
  invFun := (coefficientLinear M σ).symm
  left_inv := (coefficientLinear M σ).symm_apply_apply
  right_inv := (coefficientLinear M σ).apply_symm_apply
  map_add' := (coefficientLinear M σ).map_add
  map_smul' a x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul z m =>
      change σ (a * z) ⊗ₜ[ℚ] m = (σ a * σ z) ⊗ₜ[ℚ] m
      rw [map_mul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

theorem coefficientMap_tmul (σ : ℂ ≃+* ℂ) (z : ℂ) (m : M) :
    coefficientMap M σ (z ⊗ₜ[ℚ] m) = σ z ⊗ₜ[ℚ] m := rfl

theorem coefficientMap_commutes (σ : ℂ ≃+* ℂ) (A : Module.End ℚ M)
    (x : Complexification M) :
    coefficientMap M σ (A.baseChange ℂ x) = A.baseChange ℂ (coefficientMap M σ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z m => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

def baseChangeUnit (P : (Module.End ℚ M)ˣ) :
    (Module.End ℂ (Complexification M))ˣ :=
  Units.map (Module.End.baseChangeHom ℚ ℂ M).toMonoidHom P

theorem baseChangeUnit_apply (P : (Module.End ℚ M)ˣ) (z : ℂ) (m : M) :
    (baseChangeUnit M P).val (z ⊗ₜ[ℚ] m) = z ⊗ₜ[ℚ] P.val m := rfl

def normalizedUnit (P : (Module.End ℚ M)ˣ) (s : ℂ) (hs : s ≠ 0) :
    (Module.End ℂ (Complexification M))ˣ where
  val := s • (baseChangeUnit M P).val
  inv := s⁻¹ • (baseChangeUnit M P).inv
  val_inv := by
    rw [smul_mul_smul_comm, Units.val_inv, mul_inv_cancel₀ hs, one_smul]
  inv_val := by
    rw [smul_mul_smul_comm, Units.inv_val, inv_mul_cancel₀ hs, one_smul]

theorem normalizedUnit_tmul (P : (Module.End ℚ M)ˣ) (s : ℂ) (hs : s ≠ 0)
    (z : ℂ) (m : M) :
    (normalizedUnit M P s hs).val (z ⊗ₜ[ℚ] m) = (s * z) ⊗ₜ[ℚ] P.val m := rfl

theorem normalized_even_pow (P : (Module.End ℚ M)ˣ) (c : ℚ) (s : ℂ)
    (hs : s ≠ 0) (hsquare : s ^ 2 = (c : ℂ)) (f : ℕ)
    (hP : P.val ^ (2 * f) = (c⁻¹) ^ f • (1 : Module.End ℚ M)) :
    (normalizedUnit M P s hs).val ^ (2 * f) = 1 := by
  have hp0 := congrArg (Module.End.baseChangeHom ℚ ℂ M) hP
  change (P.val ^ (2 * f)).baseChange ℂ =
    ((c⁻¹) ^ f • (1 : Module.End ℚ M)).baseChange ℂ at hp0
  rw [LinearMap.baseChange_pow, LinearMap.baseChange_smul,
    LinearMap.baseChange_one] at hp0
  have hp : (baseChangeUnit M P).val ^ (2 * f) =
      algebraMap ℚ ℂ ((c⁻¹) ^ f) • (1 : Module.End ℂ (Complexification M)) := by
    rw [show algebraMap ℚ ℂ ((c⁻¹) ^ f) • (1 : Module.End ℂ (Complexification M)) =
      (c⁻¹) ^ f • (1 : Module.End ℂ (Complexification M)) from
      Rat.cast_smul_eq_qsmul ℂ ((c⁻¹) ^ f) (1 : Module.End ℂ (Complexification M))]
    exact hp0
  have hc : (c : ℂ) ≠ 0 := by rw [← hsquare]; exact pow_ne_zero _ hs
  change (s • (baseChangeUnit M P).val) ^ (2 * f) = 1
  rw [smul_pow, hp, smul_smul, pow_mul, hsquare, map_pow, map_inv₀,
    ← mul_pow, eq_ratCast, mul_inv_cancel₀ hc, one_pow, one_smul]

theorem normalizedUnit_even_pow (P : (Module.End ℚ M)ˣ) (c : ℚ) (s : ℂ)
    (hs : s ≠ 0) (hsquare : s ^ 2 = (c : ℂ)) (f : ℕ)
    (hP : P.val ^ (2 * f) = (c⁻¹) ^ f • (1 : Module.End ℚ M)) :
    normalizedUnit M P s hs ^ (2 * f) = 1 := by
  apply Units.ext
  exact normalized_even_pow M P c s hs hsquare f hP

theorem normalized_coefficient_return (P : (Module.End ℚ M)ˣ) (s : ℂ)
    (hs : s ≠ 0) (σ : ℂ ≃+* ℂ) (x : Complexification M) :
    coefficientMap M σ ((normalizedUnit M P s hs).val x) =
      (σ s / s) • (normalizedUnit M P s hs).val (coefficientMap M σ x) := by
  change coefficientMap M σ (s • P.val.baseChange ℂ x) =
    (σ s / s) • (s • P.val.baseChange ℂ (coefficientMap M σ x))
  rw [map_smulₛₗ, RingEquiv.coe_toRingHom, coefficientMap_commutes, smul_smul, div_mul_cancel₀ _ hs]

theorem coefficient_ratio_square (c : ℚ) (s : ℂ) (hs : s ≠ 0)
    (hsquare : s ^ 2 = (c : ℂ)) (σ : ℂ ≃+* ℂ) : (σ s / s) ^ 2 = 1 := by
  have h : σ s ^ 2 = s ^ 2 := by
    rw [← map_pow, hsquare]
    exact map_ratCast σ c
  rw [div_pow, h, div_self (pow_ne_zero _ hs)]

theorem coefficient_ratio_even_pow (c : ℚ) (s : ℂ) (hs : s ≠ 0)
    (hsquare : s ^ 2 = (c : ℂ)) (σ : ℂ ≃+* ℂ) (f : ℕ) :
    (σ s / s) ^ (2 * f) = 1 := by
  rw [pow_mul, coefficient_ratio_square c s hs hsquare σ, one_pow]

end Feit.RationalSquareRootNormalizationR27
