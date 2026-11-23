import Feit.TypeA4NormalizedComponentR14
import Feit.MatrixTensorCorrectionUnitR13
import Feit.MatrixGraphFrobeniusR3

/-! The actual tensor correction built from the same normalized longest word.
The scalar-root witness remains intermediate until the separate existence
theorem is applied. Rational matrix transport is fixed by coefficient maps. -/
noncomputable section
open TensorProduct
namespace Feit.TypeA4TensorCorrectionR14
open CoxeterHeckePresentationR2 TypeA4LongestWordR13
open TypeA4NormalizedComponentR14

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
section General
variable (q : K) (rho : TypeA K 5 q →ₐ[K] Matrix I I K) (s : K)
  (hs : s ≠ 0) (hsquare : rho (delta q) ^ 2 = s ^ 2 • 1)

def correctionUnit : (Matrix I I K ⊗[K] Matrix I I K)ˣ :=
  MatrixTensorCorrectionUnitR13.correctionUnit K I (normalized q rho s)
    (normalized_sq q rho s hs hsquare)

theorem correctionUnit_val :
    (correctionUnit q rho s hs hsquare).val =
      ((1 : Matrix I I K) ⊗ₜ[K] normalized q rho s) * MatrixTensorSwapR13.swap K I := rfl

theorem correctionUnit_sq :
    (correctionUnit q rho s hs hsquare).val ^ 2 =
      normalized q rho s ⊗ₜ[K] normalized q rho s :=
  MatrixTensorSwapR13.correction_sq K I (normalized q rho s)

theorem correctionUnit_pow_four : correctionUnit q rho s hs hsquare ^ 4 = 1 :=
  MatrixTensorCorrectionUnitR13.correctionUnit_pow_four K I (normalized q rho s)
    (normalized_sq q rho s hs hsquare)

theorem correctionUnit_conjugates_simple (i j : Fin 4) :
    (correctionUnit q rho s hs hsquare).val *
      (rho (simple q i) ⊗ₜ[K] rho (simple q j)) *
      ((correctionUnit q rho s hs hsquare)⁻¹).val =
      rho (simple q j) ⊗ₜ[K] rho (simple q i.rev) := by
  unfold correctionUnit
  rw [MatrixTensorCorrectionUnitR13.correctionUnit_conjugate,
    normalized_conjugates_simple q rho s hs hsquare]

theorem correctionUnit_conjugates_image
    (sigma : Matrix I I K →ₐ[K] Matrix I I K)
    (h : ∀ i, sigma (rho (simple q i)) = rho (simple q i.rev))
    (x y : TypeA K 5 q) :
    (correctionUnit q rho s hs hsquare).val * (rho x ⊗ₜ[K] rho y) *
      ((correctionUnit q rho s hs hsquare)⁻¹).val = rho y ⊗ₜ[K] sigma (rho x) := by
  unfold correctionUnit
  rw [MatrixTensorCorrectionUnitR13.correctionUnit_conjugate,
    conjugates_of_generator_action q rho s hs hsquare sigma h]

theorem correctionUnit_self_fixed :
    (correctionUnit q rho s hs hsquare).val *
      (correctionUnit q rho s hs hsquare).val *
      ((correctionUnit q rho s hs hsquare)⁻¹).val =
      (correctionUnit q rho s hs hsquare).val :=
  MatrixTensorCorrectionUnitR13.correctionUnit_fixed K I (normalized q rho s)
    (normalized_sq q rho s hs hsquare)

end General
section Rational
variable (L : Type*) [Field L] [CharZero L]
variable (q : ℚ) (rho : TypeA ℚ 5 q →ₐ[ℚ] Matrix I I ℚ) (s : ℚ)
  (hs : s ≠ 0) (hsquare : rho (delta q) ^ 2 = s ^ 2 • 1)

def rationalMatrixUnit : (Matrix (I × I) (I × I) L)ˣ :=
  Units.map (((algebraMap ℚ L).mapMatrix).toMonoidHom.comp
    (SplitMatrixTensorR2.matrixTensor ℚ I I).toAlgHom.toMonoidHom)
    (correctionUnit q rho s hs hsquare)

theorem rationalMatrixUnit_coefficients (sigma : L ≃+* L) :
    MatrixGraphFrobeniusR3.coefficients sigma (rationalMatrixUnit L q rho s hs hsquare) =
      rationalMatrixUnit L q rho s hs hsquare := by
  apply Units.ext
  funext i j
  change sigma (algebraMap ℚ L
    (SplitMatrixTensorR2.matrixTensor ℚ I I (correctionUnit q rho s hs hsquare).val i j)) =
      algebraMap ℚ L
        (SplitMatrixTensorR2.matrixTensor ℚ I I (correctionUnit q rho s hs hsquare).val i j)
  simp only [eq_ratCast, map_ratCast]

theorem rationalMatrixUnit_pow_four : rationalMatrixUnit L q rho s hs hsquare ^ 4 = 1 := by
  unfold rationalMatrixUnit
  rw [← map_pow, correctionUnit_pow_four, map_one]

end Rational
end Feit.TypeA4TensorCorrectionR14
