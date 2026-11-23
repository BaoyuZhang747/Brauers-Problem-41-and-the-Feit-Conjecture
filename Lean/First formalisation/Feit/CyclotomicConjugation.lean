import Feit.GaloisCompositum
import Mathlib.LinearAlgebra.Complex.Module

/-! Complex conjugation on the actual roots-of-unity closure. -/

noncomputable section
open scoped IsMulCommutative
namespace Feit

def complexConjugationRat : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ

@[simp] theorem complexConjugationRat_apply (z : ℂ) :
    complexConjugationRat z = star z := rfl

def closureConjugation : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure :=
  complexConjugationRat.restrictNormal cyclotomicClosure

@[simp] theorem closureConjugation_coe (z : cyclotomicClosure) :
    (closureConjugation z : ℂ) = star (z : ℂ) := by
  exact AlgEquiv.restrictNormal_commutes complexConjugationRat cyclotomicClosure z

theorem closureConjugation_involutive : Function.Involutive closureConjugation := by
  intro z
  apply Subtype.ext
  simp

theorem closureConjugation_commute
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    Function.Commute closureConjugation σ := by
  intro z
  exact congrArg (fun τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure => τ z)
    (mul_comm closureConjugation σ)

end Feit
