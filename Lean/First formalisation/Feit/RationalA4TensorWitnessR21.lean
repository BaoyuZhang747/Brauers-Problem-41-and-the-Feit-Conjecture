import Feit.RationalA4TensorActionR19
import Feit.HeckeRationalActionRecognitionR18

/-! Named data for the literal two-A4 tensor action on a fixed coefficient
realization. The field, representation, unit, parameters and realization are
parameters of the record; no replacement of any of them is chosen. -/
noncomputable section
open scoped TensorProduct
namespace Feit.RationalA4TensorWitnessR21
open CoxeterHeckePresentationR2

variable (K : Type*) [Field K] [CharZero K]
  {G V I : Type*} [Group G] [AddCommGroup V] [Module K V]
  (mat : CoxeterMatrix I) (param : I → ℚ) (rho : Representation K G V)
  (Psi : Algebra K mat (fun i => (param i : K)) ≃ₐ[K]
    Representation.IntertwiningMap rho rho)
  (s : ℚ) (D : (Module.End K V)ˣ)

def tensorRealization
    (eH : Algebra ℚ mat param ≃ₐ[ℚ]
      (TypeA ℚ 5 (s ^ 2) ⊗[ℚ] TypeA ℚ 5 (s ^ 2))) :
    K ⊗[ℚ] (TypeA ℚ 5 (s ^ 2) ⊗[ℚ] TypeA ℚ 5 (s ^ 2)) ≃ₐ[K]
      Representation.IntertwiningMap rho rho :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans
    (HeckeRationalActionRecognitionR18.rationalEquiv K mat param rho Psi)

structure Witness where
  nonzero : s ≠ 0
  decomposition : Algebra ℚ mat param ≃ₐ[ℚ]
    (TypeA ℚ 5 (s ^ 2) ⊗[ℚ] TypeA ℚ 5 (s ^ 2))
  parameters : ∀ i, param i = s ^ 2
  action : RationalA4TensorActionR19.Holds s nonzero rho
    (tensorRealization K mat param rho Psi s decomposition) D

theorem nonempty_of_exists
    (h : ∃ hs : s ≠ 0,
      ∃ eH : Algebra ℚ mat param ≃ₐ[ℚ]
        (TypeA ℚ 5 (s ^ 2) ⊗[ℚ] TypeA ℚ 5 (s ^ 2)),
        (∀ i, param i = s ^ 2) ∧
        RationalA4TensorActionR19.Holds s hs rho
          (tensorRealization K mat param rho Psi s eH) D) :
    Nonempty (Witness K mat param rho Psi s D) := by
  obtain ⟨hs, eH, hp, ha⟩ := h
  exact ⟨⟨hs, eH, hp, ha⟩⟩

end Feit.RationalA4TensorWitnessR21
