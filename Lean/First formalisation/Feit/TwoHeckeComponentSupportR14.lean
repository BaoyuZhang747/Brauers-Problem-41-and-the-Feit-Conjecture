import Feit.TypeA4RationalSupportFixedR14
import Feit.SplitChosenInterchangeR14

/-! Two original generator families suffice for coefficient invariance of
the chosen interchange. The chosen isomorphism need not carry one named
generator family to the other: each whole component is fixed first. -/
noncomputable section
open TensorProduct
namespace Feit.TwoHeckeComponentSupportR14
open CoxeterHeckePresentationR2 TypeA4LongestWordR13

variable {A B C : Type*} [Ring A] [Ring B] [Ring C]
  [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ C]

theorem tensor_fixed (qA qB : ℚ)
    (rhoA : TypeA ℚ 5 qA →ₐ[ℚ] A) (hA : Function.Surjective rhoA)
    (rhoB : TypeA ℚ 5 qB →ₐ[ℚ] B) (hB : Function.Surjective rhoB)
    (f : A ⊗[ℚ] B →ₐ[ℚ] C) (tau : C →+* C)
    (hleft : ∀ i, tau (f (rhoA (simple qA i) ⊗ₜ[ℚ] (1 : B))) =
      f (rhoA (simple qA i) ⊗ₜ[ℚ] (1 : B)))
    (hright : ∀ i, tau (f ((1 : A) ⊗ₜ[ℚ] rhoB (simple qB i))) =
      f ((1 : A) ⊗ₜ[ℚ] rhoB (simple qB i)))
    (z : A ⊗[ℚ] B) : tau (f z) = f z := by
  have hl (x : A) : tau (f (x ⊗ₜ[ℚ] (1 : B))) = f (x ⊗ₜ[ℚ] (1 : B)) :=
    TypeA4RationalSupportFixedR14.component_fixed qA rhoA hA
      (f.comp (Algebra.TensorProduct.includeLeft : A →ₐ[ℚ] A ⊗[ℚ] B)) tau hleft x
  have hr (y : B) : tau (f ((1 : A) ⊗ₜ[ℚ] y)) = f ((1 : A) ⊗ₜ[ℚ] y) :=
    TypeA4RationalSupportFixedR14.component_fixed qB rhoB hB
      (f.comp (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A ⊗[ℚ] B)) tau hright y
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
      have hz : x ⊗ₜ[ℚ] y =
          (x ⊗ₜ[ℚ] (1 : B)) * ((1 : A) ⊗ₜ[ℚ] y) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hz, map_mul, map_mul, hl, hr]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem interchange_fixed {I : Type*} [Fintype I] [DecidableEq I]
    (m : A ≃ₐ[ℚ] Matrix I I ℚ) (e : A ≃ₐ[ℚ] B) (qA qB : ℚ)
    (rhoA : TypeA ℚ 5 qA →ₐ[ℚ] A) (hA : Function.Surjective rhoA)
    (rhoB : TypeA ℚ 5 qB →ₐ[ℚ] B) (hB : Function.Surjective rhoB)
    (f : A ⊗[ℚ] B →ₐ[ℚ] C) (tau : C →+* C)
    (hleft : ∀ i, tau (f (rhoA (simple qA i) ⊗ₜ[ℚ] (1 : B))) =
      f (rhoA (simple qA i) ⊗ₜ[ℚ] (1 : B)))
    (hright : ∀ i, tau (f ((1 : A) ⊗ₜ[ℚ] rhoB (simple qB i))) =
      f ((1 : A) ⊗ₜ[ℚ] rhoB (simple qB i))) :
    tau (f (SplitChosenInterchangeR14.interchangeUnit m e).val) =
      f (SplitChosenInterchangeR14.interchangeUnit m e).val :=
  tensor_fixed qA qB rhoA hA rhoB hB f tau hleft hright _

end Feit.TwoHeckeComponentSupportR14
