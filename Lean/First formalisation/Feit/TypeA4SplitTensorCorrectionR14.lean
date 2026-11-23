import Feit.TypeA4RationalComponentRootsR14
import Feit.TypeA4NormalizedComponentR14
import Feit.SplitTensorCorrectionR14
import Feit.TypeA4RationalSupportFixedR14

/-! The actual correction for any chosen split rational A4 component.
The root is constructed from the same quotient and longest word. Neither
root existence, positivity, normalized opposition nor tensor fixedness is
an additional hypothesis. Coefficient similarities are arbitrary ambient
ring homomorphisms fixing the original embedded generator families. -/
noncomputable section
open TensorProduct
namespace Feit.TypeA4SplitTensorCorrectionR14
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2 HeckeAbsoluteSimpleInputR2
open TypeA4LongestWordR13

variable {A I : Type} [Ring A] [Algebra ℚ A]
  [Fintype I] [DecidableEq I] [Nonempty I]
variable (hBasis : TypeABasisInput.{0}) (hAbsolute : TypeAAbsoluteSimpleInput.{0,0})
  (r : ℚ) (hr : r ≠ 0) (rho : TypeA ℚ 5 (r ^ 2) →ₐ[ℚ] A)
  (hrho : Function.Surjective rho) (e : A ≃ₐ[ℚ] Matrix I I ℚ)

def scalar : ℚ := Classical.choose
  (TypeA4RationalComponentRootsR14.exists_nonzero_square_scalar
    hBasis hAbsolute r hr (e.toAlgHom.comp rho) (e.surjective.comp hrho))

theorem scalar_ne_zero : scalar hBasis hAbsolute r hr rho hrho e ≠ 0 :=
  (Classical.choose_spec
    (TypeA4RationalComponentRootsR14.exists_nonzero_square_scalar
      hBasis hAbsolute r hr (e.toAlgHom.comp rho) (e.surjective.comp hrho))).1

theorem scalar_square :
    (e.toAlgHom.comp rho) (delta (r ^ 2)) ^ 2 =
      scalar hBasis hAbsolute r hr rho hrho e ^ 2 • (1 : Matrix I I ℚ) :=
  (Classical.choose_spec
    (TypeA4RationalComponentRootsR14.exists_nonzero_square_scalar
      hBasis hAbsolute r hr (e.toAlgHom.comp rho) (e.surjective.comp hrho))).2

def unit : Aˣ := Units.map e.symm.toAlgHom.toMonoidHom
  (TypeA4NormalizedComponentR14.normalizedUnit (r ^ 2) (e.toAlgHom.comp rho)
    (scalar hBasis hAbsolute r hr rho hrho e)
    (scalar_ne_zero hBasis hAbsolute r hr rho hrho e)
    (scalar_square hBasis hAbsolute r hr rho hrho e))

theorem unit_val :
    (unit hBasis hAbsolute r hr rho hrho e).val =
      (scalar hBasis hAbsolute r hr rho hrho e)⁻¹ • rho (delta (r ^ 2)) := by
  change e.symm ((scalar hBasis hAbsolute r hr rho hrho e)⁻¹ •
    e (rho (delta (r ^ 2)))) = _
  rw [map_smul, AlgEquiv.symm_apply_apply]

theorem unit_inv_val :
    ((unit hBasis hAbsolute r hr rho hrho e)⁻¹).val =
      (unit hBasis hAbsolute r hr rho hrho e).val := rfl

theorem unit_sq : unit hBasis hAbsolute r hr rho hrho e ^ 2 = 1 := by
  unfold unit
  rw [← map_pow, TypeA4NormalizedComponentR14.normalizedUnit_sq, map_one]

theorem unit_conjugates_simple (i : Fin 4) :
    (unit hBasis hAbsolute r hr rho hrho e).val * rho (simple (r ^ 2) i) *
      ((unit hBasis hAbsolute r hr rho hrho e)⁻¹).val = rho (simple (r ^ 2) i.rev) := by
  have h := congrArg e.symm
    (TypeA4NormalizedComponentR14.normalized_conjugates_simple
      (r ^ 2) (e.toAlgHom.comp rho) (scalar hBasis hAbsolute r hr rho hrho e)
      (scalar_ne_zero hBasis hAbsolute r hr rho hrho e)
      (scalar_square hBasis hAbsolute r hr rho hrho e) i)
  rw [unit_inv_val, unit_val]
  simpa only [TypeA4NormalizedComponentR14.normalized, map_mul, map_smul,
    AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply] using h

theorem unit_conjugates (sigma : A →ₐ[ℚ] A)
    (hsigma : ∀ i, sigma (rho (simple (r ^ 2) i)) = rho (simple (r ^ 2) i.rev))
    (x : A) :
    (unit hBasis hAbsolute r hr rho hrho e).val * x *
      ((unit hBasis hAbsolute r hr rho hrho e)⁻¹).val = sigma x := by
  let sigmaM := e.toAlgHom.comp (sigma.comp e.symm.toAlgHom)
  have hM : ∀ i, sigmaM ((e.toAlgHom.comp rho) (simple (r ^ 2) i)) =
      (e.toAlgHom.comp rho) (simple (r ^ 2) i.rev) := by
    intro i
    change e (sigma (e.symm (e (rho (simple (r ^ 2) i))))) = _
    rw [AlgEquiv.symm_apply_apply, hsigma]
    rfl
  obtain ⟨a, rfl⟩ := hrho x
  have h := congrArg e.symm
    (TypeA4NormalizedComponentR14.conjugates_of_generator_action
      (r ^ 2) (e.toAlgHom.comp rho) (scalar hBasis hAbsolute r hr rho hrho e)
      (scalar_ne_zero hBasis hAbsolute r hr rho hrho e)
      (scalar_square hBasis hAbsolute r hr rho hrho e) sigmaM hM a)
  rw [unit_inv_val, unit_val]
  simpa only [sigmaM, TypeA4NormalizedComponentR14.normalized, map_mul, map_smul,
    AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply] using h

def correctionUnit : (A ⊗[ℚ] A)ˣ :=
  SplitTensorCorrectionR14.correctionUnit e (unit hBasis hAbsolute r hr rho hrho e)
    (unit_sq hBasis hAbsolute r hr rho hrho e)

theorem correctionUnit_sq :
    (correctionUnit hBasis hAbsolute r hr rho hrho e).val ^ 2 =
      (unit hBasis hAbsolute r hr rho hrho e).val ⊗ₜ[ℚ]
        (unit hBasis hAbsolute r hr rho hrho e).val :=
  SplitTensorCorrectionR14.correctionUnit_sq e _ _

theorem correctionUnit_pow_four : correctionUnit hBasis hAbsolute r hr rho hrho e ^ 4 = 1 :=
  SplitTensorCorrectionR14.correctionUnit_pow_four e _ _

theorem correctionUnit_conjugate (x y : A) :
    (correctionUnit hBasis hAbsolute r hr rho hrho e).val * (x ⊗ₜ[ℚ] y) *
      ((correctionUnit hBasis hAbsolute r hr rho hrho e)⁻¹).val =
      y ⊗ₜ[ℚ] ((unit hBasis hAbsolute r hr rho hrho e).val * x *
        ((unit hBasis hAbsolute r hr rho hrho e)⁻¹).val) := by
  rw [unit_inv_val]
  exact SplitTensorCorrectionR14.correctionUnit_conjugate e _ _ x y

theorem correctionUnit_alpha (alpha : A ⊗[ℚ] A →ₐ[ℚ] A ⊗[ℚ] A)
    (halpha : ∀ x y : A, alpha (x ⊗ₜ[ℚ] y) =
      y ⊗ₜ[ℚ] ((unit hBasis hAbsolute r hr rho hrho e).val * x *
        ((unit hBasis hAbsolute r hr rho hrho e)⁻¹).val)) :
    (∀ z, alpha z = (correctionUnit hBasis hAbsolute r hr rho hrho e).val * z *
      ((correctionUnit hBasis hAbsolute r hr rho hrho e)⁻¹).val) ∧
      alpha (correctionUnit hBasis hAbsolute r hr rho hrho e).val =
        (correctionUnit hBasis hAbsolute r hr rho hrho e).val := by
  have ha : ∀ x y : A, alpha (x ⊗ₜ[ℚ] y) =
      y ⊗ₜ[ℚ] ((unit hBasis hAbsolute r hr rho hrho e).val * x *
        (unit hBasis hAbsolute r hr rho hrho e).val) := by
    simpa only [unit_inv_val] using halpha
  exact ⟨SplitTensorCorrectionR14.correctionUnit_alpha e _ _ alpha ha,
    SplitTensorCorrectionR14.correctionUnit_alpha_fixed e _ _ alpha ha⟩

theorem unit_coefficient_fixed {C : Type*} [Ring C] [Algebra ℚ C]
    (embed : A →ₐ[ℚ] C) (tau : C →+* C)
    (h : ∀ i, tau (embed (rho (simple (r ^ 2) i))) = embed (rho (simple (r ^ 2) i))) :
    tau (embed (unit hBasis hAbsolute r hr rho hrho e).val) =
      embed (unit hBasis hAbsolute r hr rho hrho e).val :=
  TypeA4RationalSupportFixedR14.component_fixed (r ^ 2) rho hrho embed tau h _

theorem correctionUnit_coefficient_fixed {C : Type*} [Ring C] [Algebra ℚ C]
    (embed : A ⊗[ℚ] A →ₐ[ℚ] C) (tau : C →+* C)
    (hleft : ∀ i, tau (embed (rho (simple (r ^ 2) i) ⊗ₜ[ℚ] (1 : A))) =
      embed (rho (simple (r ^ 2) i) ⊗ₜ[ℚ] (1 : A)))
    (hright : ∀ i, tau (embed ((1 : A) ⊗ₜ[ℚ] rho (simple (r ^ 2) i))) =
      embed ((1 : A) ⊗ₜ[ℚ] rho (simple (r ^ 2) i))) :
    tau (embed (correctionUnit hBasis hAbsolute r hr rho hrho e).val) =
      embed (correctionUnit hBasis hAbsolute r hr rho hrho e).val :=
  TypeA4RationalSupportFixedR14.tensor_fixed (r ^ 2) rho hrho embed tau hleft hright _

end Feit.TypeA4SplitTensorCorrectionR14
