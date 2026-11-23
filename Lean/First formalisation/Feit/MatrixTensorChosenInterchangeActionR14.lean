import Feit.MatrixTensorChosenInterchangeR14
import Feit.TypeA4RationalSupportFixedR14

/-! The prescribed interchange acts on the entire tensor algebra, and the
constructed interchange unit is fixed by an actual coefficient similarity
fixing the two original rational generator families. -/
noncomputable section
open TensorProduct
namespace Feit.MatrixTensorChosenInterchangeActionR14
open MatrixTensorChosenInterchangeR14
open CoxeterHeckePresentationR2 TypeA4LongestWordR13

variable {K I A : Type*} [CommSemiring K] [Fintype I] [DecidableEq I]
  [Semiring A] [Algebra K A]

theorem implements (e : Matrix I I K ≃ₐ[K] A)
    (alpha : Matrix I I K ⊗[K] A →ₐ[K] Matrix I I K ⊗[K] A)
    (halpha : ∀ (x : Matrix I I K) (y : A),
      alpha (x ⊗ₜ[K] y) = e.symm y ⊗ₜ[K] e x)
    (z : Matrix I I K ⊗[K] A) :
    alpha z = (interchangeUnit e).val * z * ((interchangeUnit e)⁻¹).val := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero, zero_mul]
  | tmul x y => rw [halpha, interchangeUnit_conjugate]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, add_mul]

theorem prescribed_fixed (e : Matrix I I K ≃ₐ[K] A)
    (alpha : Matrix I I K ⊗[K] A →ₐ[K] Matrix I I K ⊗[K] A)
    (halpha : ∀ (x : Matrix I I K) (y : A),
      alpha (x ⊗ₜ[K] y) = e.symm y ⊗ₜ[K] e x) :
    alpha (interchangeUnit e).val = (interchangeUnit e).val := by
  rw [implements e alpha halpha, interchangeUnit_fixed]

section Rational
variable {C D : Type*} [Ring C] [Ring D] [Algebra ℚ C] [Algebra ℚ D]

theorem coefficient_similarity_fixed (q : ℚ)
    (rho : TypeA ℚ 5 q →ₐ[ℚ] Matrix I I ℚ) (hrho : Function.Surjective rho)
    (e : Matrix I I ℚ ≃ₐ[ℚ] C) (f : Matrix I I ℚ ⊗[ℚ] C →ₐ[ℚ] D)
    (tau : D →+* D)
    (hleft : ∀ i, tau (f (rho (simple q i) ⊗ₜ[ℚ] (1 : C))) =
      f (rho (simple q i) ⊗ₜ[ℚ] (1 : C)))
    (hright : ∀ i, tau (f ((1 : Matrix I I ℚ) ⊗ₜ[ℚ] e (rho (simple q i)))) =
      f ((1 : Matrix I I ℚ) ⊗ₜ[ℚ] e (rho (simple q i)))) :
    tau (f (interchangeUnit e).val) = f (interchangeUnit e).val := by
  apply TypeA4RationalSupportFixedR14.tensor_fixed q rho hrho
    (f.comp (tensorEquiv e).toAlgHom) tau
  · intro i
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_algHom, tensorEquiv_tmul, map_one]
      using hleft i
  · intro i
    exact hright i

end Rational
end Feit.MatrixTensorChosenInterchangeActionR14
