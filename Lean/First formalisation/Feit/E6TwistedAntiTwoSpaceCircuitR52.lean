import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! The literal two-space circuit in the exceptional twisted E6 proof.
J is the normalized averaging equivalence V_lambda -> V_lambda_inverse;
P and Q are the two successive Frobenius pullbacks. Their actual source
construction and inverse identities are separate original obligations.
The circuit, its period and the different even/odd formulas are derived here,
rather than being assumed as independent published inputs. -/

namespace Feit.E6TwistedAntiTwoSpaceCircuitR52

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
  (J P : V ≃ₗ[K] W) (Q : W ≃ₗ[K] V)

/-- The manuscript's A = J_inverse P on the same induced space. -/
def corrected : V ≃ₗ[K] V := P.trans J.symm

/-- The literal second Frobenius iterate on the same induced space. -/
def fieldSquare : V ≃ₗ[K] V := P.trans Q

variable (hcomm : J.trans Q = P.trans J.symm)

include hcomm in
theorem corrected_square : corrected J P ^ 2 = fieldSquare P Q := by
  ext x
  change J.symm (P (J.symm (P x))) = Q (P x)
  have h := congrArg (fun e : V ≃ₗ[K] V => e (J.symm (P x))) hcomm
  simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using h.symm

include hcomm in
theorem corrected_even_power (m : ℕ) :
    corrected J P ^ (2 * m) = fieldSquare P Q ^ m := by
  rw [pow_mul, corrected_square J P Q hcomm]

/- For odd f the extra J_inverse remains; it must not be dropped. -/
include hcomm in
theorem corrected_odd_power (m : ℕ) :
    corrected J P ^ (2 * m + 1) =
      ((fieldSquare P Q ^ m).trans P).trans J.symm := by
  rw [pow_succ', corrected_even_power J P Q hcomm]
  rfl

include hcomm in
theorem corrected_period (f : ℕ) (hperiod : fieldSquare P Q ^ f = 1) :
    corrected J P ^ (2 * f) = 1 := by
  rw [corrected_even_power J P Q hcomm, hperiod]

include hcomm in
theorem corrected_even_f (f m : ℕ) (hf : f = 2 * m) :
    corrected J P ^ f = fieldSquare P Q ^ m := by
  rw [hf, corrected_even_power J P Q hcomm]

include hcomm in
theorem corrected_odd_f (f m : ℕ) (hf : f = 2 * m + 1) :
    corrected J P ^ f = ((fieldSquare P Q ^ m).trans P).trans J.symm := by
  rw [hf, corrected_odd_power J P Q hcomm]

end Feit.E6TwistedAntiTwoSpaceCircuitR52
