import Feit.MatrixTensorChosenInterchangeR14
import Feit.TypeA4RationalSupportFixedR14

/-! The actual pure interchange for an original split rational component and
its chosen companion. The matrix permutation unit is transported through the
given splitting, while coefficient fixedness uses the original quotient map. -/
noncomputable section
open TensorProduct
namespace Feit.SplitChosenInterchangeR14
open CoxeterHeckePresentationR2 TypeA4LongestWordR13

variable {A B I : Type*} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B]
  [Fintype I] [DecidableEq I]

def tensorEquiv (m : A ≃ₐ[ℚ] Matrix I I ℚ) :
    Matrix I I ℚ ⊗[ℚ] B ≃ₐ[ℚ] A ⊗[ℚ] B :=
  Algebra.TensorProduct.congr m.symm (AlgEquiv.refl : B ≃ₐ[ℚ] B)

theorem tensorEquiv_tmul (m : A ≃ₐ[ℚ] Matrix I I ℚ)
    (x : Matrix I I ℚ) (y : B) :
    tensorEquiv m (x ⊗ₜ[ℚ] y) = m.symm x ⊗ₜ[ℚ] y := rfl

def interchangeUnit (m : A ≃ₐ[ℚ] Matrix I I ℚ) (e : A ≃ₐ[ℚ] B) : (A ⊗[ℚ] B)ˣ :=
  Units.map (tensorEquiv m).toAlgHom.toMonoidHom
    (MatrixTensorChosenInterchangeR14.interchangeUnit (m.symm.trans e))

theorem interchangeUnit_val (m : A ≃ₐ[ℚ] Matrix I I ℚ) (e : A ≃ₐ[ℚ] B) :
    (interchangeUnit m e).val = tensorEquiv m
      (MatrixTensorChosenInterchangeR14.interchangeUnit (m.symm.trans e)).val := rfl

theorem interchangeUnit_inv_val (m : A ≃ₐ[ℚ] Matrix I I ℚ) (e : A ≃ₐ[ℚ] B) :
    ((interchangeUnit m e)⁻¹).val = tensorEquiv m
      ((MatrixTensorChosenInterchangeR14.interchangeUnit (m.symm.trans e))⁻¹).val := rfl

theorem interchangeUnit_sq (m : A ≃ₐ[ℚ] Matrix I I ℚ) (e : A ≃ₐ[ℚ] B) :
    interchangeUnit m e ^ 2 = 1 := by
  unfold interchangeUnit
  rw [← map_pow, MatrixTensorChosenInterchangeR14.interchangeUnit_sq, map_one]

theorem interchangeUnit_conjugate (m : A ≃ₐ[ℚ] Matrix I I ℚ) (e : A ≃ₐ[ℚ] B)
    (x : A) (y : B) :
    (interchangeUnit m e).val * (x ⊗ₜ[ℚ] y) * ((interchangeUnit m e)⁻¹).val =
      e.symm y ⊗ₜ[ℚ] e x := by
  have h := congrArg (tensorEquiv m)
    (MatrixTensorChosenInterchangeR14.interchangeUnit_conjugate
      (m.symm.trans e) (m x) y)
  simpa only [interchangeUnit_val, interchangeUnit_inv_val, map_mul, tensorEquiv_tmul,
    AlgEquiv.symm_trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_symm,
    AlgEquiv.symm_apply_apply] using h

theorem implements (m : A ≃ₐ[ℚ] Matrix I I ℚ) (e : A ≃ₐ[ℚ] B)
    (alpha : A ⊗[ℚ] B →ₐ[ℚ] A ⊗[ℚ] B)
    (halpha : ∀ (x : A) (y : B), alpha (x ⊗ₜ[ℚ] y) = e.symm y ⊗ₜ[ℚ] e x)
    (z : A ⊗[ℚ] B) :
    alpha z = (interchangeUnit m e).val * z * ((interchangeUnit m e)⁻¹).val := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero, zero_mul]
  | tmul x y => exact (halpha x y).trans (interchangeUnit_conjugate m e x y).symm
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, add_mul]

theorem prescribed_fixed (m : A ≃ₐ[ℚ] Matrix I I ℚ) (e : A ≃ₐ[ℚ] B)
    (alpha : A ⊗[ℚ] B →ₐ[ℚ] A ⊗[ℚ] B)
    (halpha : ∀ (x : A) (y : B), alpha (x ⊗ₜ[ℚ] y) = e.symm y ⊗ₜ[ℚ] e x) :
    alpha (interchangeUnit m e).val = (interchangeUnit m e).val := by
  rw [implements m e alpha halpha, mul_assoc, Units.mul_inv, mul_one]

theorem coefficient_similarity_fixed {C : Type*} [Ring C] [Algebra ℚ C]
    (m : A ≃ₐ[ℚ] Matrix I I ℚ) (e : A ≃ₐ[ℚ] B)
    (q : ℚ) (rho : TypeA ℚ 5 q →ₐ[ℚ] A) (hrho : Function.Surjective rho)
    (f : A ⊗[ℚ] B →ₐ[ℚ] C) (tau : C →+* C)
    (hleft : ∀ i, tau (f (rho (simple q i) ⊗ₜ[ℚ] (1 : B))) =
      f (rho (simple q i) ⊗ₜ[ℚ] (1 : B)))
    (hright : ∀ i, tau (f ((1 : A) ⊗ₜ[ℚ] e (rho (simple q i)))) =
      f ((1 : A) ⊗ₜ[ℚ] e (rho (simple q i)))) :
    tau (f (interchangeUnit m e).val) = f (interchangeUnit m e).val := by
  let t : A ⊗[ℚ] A ≃ₐ[ℚ] A ⊗[ℚ] B :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[ℚ] A) e
  have hl : ∀ i, tau ((f.comp t.toAlgHom) (rho (simple q i) ⊗ₜ[ℚ] (1 : A))) =
      (f.comp t.toAlgHom) (rho (simple q i) ⊗ₜ[ℚ] (1 : A)) := by
    intro i
    change tau (f (rho (simple q i) ⊗ₜ[ℚ] e (1 : A))) =
      f (rho (simple q i) ⊗ₜ[ℚ] e (1 : A))
    simpa only [map_one] using hleft i
  have hr : ∀ i, tau ((f.comp t.toAlgHom) ((1 : A) ⊗ₜ[ℚ] rho (simple q i))) =
      (f.comp t.toAlgHom) ((1 : A) ⊗ₜ[ℚ] rho (simple q i)) := by
    intro i
    change tau (f ((1 : A) ⊗ₜ[ℚ] e (rho (simple q i)))) =
      f ((1 : A) ⊗ₜ[ℚ] e (rho (simple q i)))
    exact hright i
  have h := TypeA4RationalSupportFixedR14.tensor_fixed q rho hrho
    (f.comp t.toAlgHom) tau hl hr (t.symm (interchangeUnit m e).val)
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.apply_symm_apply] using h

end Feit.SplitChosenInterchangeR14
