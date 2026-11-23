import Feit.TypeA4LongestWordR13
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.TensorProduct.Basic

/-! A coefficient similarity fixing the original rational Hecke generators
fixes their whole quotient component, including every chosen matrix unit.
For the two-factor support algebra the same conclusion follows from the
two original generator families. The ambient map is a genuine ring hom,
so this covers semilinear coefficient similarities as well as linear ones. -/
noncomputable section
open TensorProduct
namespace Feit.TypeA4RationalSupportFixedR14
open CoxeterHeckePresentationR2 TypeA4LongestWordR13

variable {A B : Type*} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B]

theorem component_fixed (q : ℚ) (rho : TypeA ℚ 5 q →ₐ[ℚ] A)
    (hrho : Function.Surjective rho) (e : A →ₐ[ℚ] B) (tau : B →+* B)
    (h : ∀ i, tau (e (rho (simple q i))) = e (rho (simple q i)))
    (x : A) : tau (e x) = e x := by
  have he : tau.toRatAlgHom.comp (e.comp rho) = e.comp rho := by
    apply CoxeterHeckePresentationR2.hom_ext ℚ (CoxeterMatrix.A 4) (fun _ => q)
    intro i
    exact h i
  obtain ⟨y, rfl⟩ := hrho x
  exact congrArg (fun f : TypeA ℚ 5 q →ₐ[ℚ] B => f y) he

theorem tensor_fixed (q : ℚ) (rho : TypeA ℚ 5 q →ₐ[ℚ] A)
    (hrho : Function.Surjective rho) (e : A ⊗[ℚ] A →ₐ[ℚ] B)
    (tau : B →+* B)
    (hleft : ∀ i, tau (e (rho (simple q i) ⊗ₜ[ℚ] (1 : A))) =
      e (rho (simple q i) ⊗ₜ[ℚ] (1 : A)))
    (hright : ∀ i, tau (e ((1 : A) ⊗ₜ[ℚ] rho (simple q i))) =
      e ((1 : A) ⊗ₜ[ℚ] rho (simple q i)))
    (z : A ⊗[ℚ] A) : tau (e z) = e z := by
  have hl (x : A) : tau (e (x ⊗ₜ[ℚ] (1 : A))) = e (x ⊗ₜ[ℚ] (1 : A)) :=
    component_fixed q rho hrho
      (e.comp (Algebra.TensorProduct.includeLeft : A →ₐ[ℚ] A ⊗[ℚ] A)) tau hleft x
  have hr (x : A) : tau (e ((1 : A) ⊗ₜ[ℚ] x)) = e ((1 : A) ⊗ₜ[ℚ] x) :=
    component_fixed q rho hrho
      (e.comp (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] A ⊗[ℚ] A)) tau hright x
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
      have hz : x ⊗ₜ[ℚ] y =
          (x ⊗ₜ[ℚ] (1 : A)) * ((1 : A) ⊗ₜ[ℚ] y) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hz, map_mul, map_mul, hl, hr]
  | add x y hx hy => simp only [map_add, hx, hy]

end Feit.TypeA4RationalSupportFixedR14
