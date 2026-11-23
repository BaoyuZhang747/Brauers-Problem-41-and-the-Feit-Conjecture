import Feit.MatrixTensorCorrectionUnitR13

/-! Pure factor interchange across a chosen algebra isomorphism. The same
actual permutation unit is transported along id tensor e; no swap operator
or conjugation formula is supplied as a hypothesis. -/
noncomputable section
open TensorProduct
namespace Feit.MatrixTensorChosenInterchangeR14

variable {K I A : Type*} [CommSemiring K] [Fintype I] [DecidableEq I]
  [Semiring A] [Algebra K A]

def tensorEquiv (e : Matrix I I K ≃ₐ[K] A) :
    Matrix I I K ⊗[K] Matrix I I K ≃ₐ[K] Matrix I I K ⊗[K] A :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : Matrix I I K ≃ₐ[K] Matrix I I K) e

theorem tensorEquiv_tmul (e : Matrix I I K ≃ₐ[K] A) (x y : Matrix I I K) :
    tensorEquiv e (x ⊗ₜ[K] y) = x ⊗ₜ[K] e y := rfl

def interchangeUnit (e : Matrix I I K ≃ₐ[K] A) : (Matrix I I K ⊗[K] A)ˣ :=
  Units.map (tensorEquiv e).toAlgHom.toMonoidHom
    (MatrixTensorCorrectionUnitR13.swapUnit K I)

theorem interchangeUnit_sq (e : Matrix I I K ≃ₐ[K] A) :
    interchangeUnit e ^ 2 = 1 := by
  unfold interchangeUnit
  rw [← map_pow, MatrixTensorCorrectionUnitR13.swapUnit_sq, map_one]

theorem interchangeUnit_conjugate (e : Matrix I I K ≃ₐ[K] A)
    (x : Matrix I I K) (y : A) :
    (interchangeUnit e).val * (x ⊗ₜ[K] y) * ((interchangeUnit e)⁻¹).val =
      e.symm y ⊗ₜ[K] e x := by
  have h := congrArg (tensorEquiv e)
    (MatrixTensorCorrectionUnitR13.swapUnit_conjugate K I x (e.symm y))
  simp only [map_mul, tensorEquiv_tmul, AlgEquiv.apply_symm_apply] at h
  exact h

theorem interchangeUnit_fixed (e : Matrix I I K ≃ₐ[K] A) :
    (interchangeUnit e).val * (interchangeUnit e).val *
      ((interchangeUnit e)⁻¹).val = (interchangeUnit e).val := by
  rw [mul_assoc, Units.mul_inv, mul_one]

end Feit.MatrixTensorChosenInterchangeR14
