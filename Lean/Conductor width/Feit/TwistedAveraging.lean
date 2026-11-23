import Feit.TwistedGroupAlgebraUnits
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Actual averaging under the twisted basis units

Conjugation of linear maps removes the scalar factor of a projective basis.
The averaged map therefore commutes with the actual twisted algebra action.
No semisimplicity or matrix-degree assertion is an input.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open ProjectiveCochains
open scoped BigOperators

section UnitConjugation
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

def unitConjugation (u : Aˣ) : Module.End K A ≃ₗ[K] Module.End K A :=
  (Units.mulLeftLinearEquiv K A u).conj

theorem unitConjugation_apply (u : Aˣ) (π : Module.End K A) (a : A) :
    unitConjugation u π a = (u : A) * π ((↑(u⁻¹) : A) * a) := rfl

theorem unitConjugation_mul (u v : Aˣ) (π : Module.End K A) :
    unitConjugation (u * v) π = unitConjugation u (unitConjugation v π) := by
  ext a
  simp only [unitConjugation_apply, Units.val_mul, mul_inv_rev, mul_assoc]

theorem unitConjugation_scalar (r : Kˣ) (u : Aˣ) (π : Module.End K A) :
    unitConjugation (Units.map (algebraMap K A) r * u) π = unitConjugation u π := by
  ext a
  change (algebraMap K A (r : K) * (u : A)) *
    π (((↑(u⁻¹) : A) * algebraMap K A (↑(r⁻¹) : K)) * a) = _
  simp only [Algebra.algebraMap_eq_smul_one, one_mul, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, mul_one, map_smul, smul_smul]
  simp
  rfl

end UnitConjugation

variable {P K : Type*} [Group P] [Fintype P] [DecidableEq P] [Field K]
variable (f : P → P → Kˣ) (hf : IsTwoCocycle f) (hn : IsNormalized f)

theorem basisUnit_mul (x y : P) :
    basisUnit f hf hn x * basisUnit f hf hn y =
      Units.map (algebraMap K (algebra f hf hn)) (f x y) * basisUnit f hf hn (x * y) := by
  apply Units.ext
  change basisElement f hf hn x * basisElement f hf hn y =
    algebraMap K (algebra f hf hn) (f x y : K) * basisElement f hf hn (x * y)
  rw [basisElement_mul, Algebra.smul_def]

def basisConjugation (x : P) :
    Module.End K (algebra f hf hn) ≃ₗ[K] Module.End K (algebra f hf hn) :=
  unitConjugation (basisUnit f hf hn x)

theorem basisConjugation_mul (x y : P) (π : Module.End K (algebra f hf hn)) :
    basisConjugation f hf hn (x * y) π =
      basisConjugation f hf hn x (basisConjugation f hf hn y π) := by
  change unitConjugation _ _ = unitConjugation _ (unitConjugation _ _)
  rw [← unitConjugation_mul, basisUnit_mul, unitConjugation_scalar]

def average (π : Module.End K (algebra f hf hn)) : Module.End K (algebra f hf hn) :=
  (Fintype.card P : K)⁻¹ • ∑ x : P, basisConjugation f hf hn x π

theorem basisConjugation_average (π : Module.End K (algebra f hf hn)) (x : P) :
    basisConjugation f hf hn x (average f hf hn π) = average f hf hn π := by
  simp only [average, map_smul, map_sum, ← basisConjugation_mul]
  congr 1
  exact Fintype.sum_bijective (x * ·) (Group.mulLeft_bijective x) _ _ (fun _ => rfl)

theorem average_mul_basis (π : Module.End K (algebra f hf hn)) (x : P)
    (a : algebra f hf hn) :
    average f hf hn π (basisElement f hf hn x * a) =
      basisElement f hf hn x * average f hf hn π a := by
  have h := congrArg (fun T : Module.End K (algebra f hf hn) =>
    T (basisElement f hf hn x * a)) (basisConjugation_average f hf hn π x)
  change (basisUnit f hf hn x : algebra f hf hn) *
    average f hf hn π ((↑((basisUnit f hf hn x)⁻¹) : algebra f hf hn) *
      ((basisUnit f hf hn x : algebra f hf hn) * a)) = _ at h
  rw [← mul_assoc, Units.inv_mul, one_mul] at h
  exact h.symm

theorem element_eq_sum_basis (a : P → K) :
    element f hf hn a = ∑ x, a x • basisElement f hf hn x := by
  apply Subtype.ext
  change encode f a = (algebra f hf hn).val (∑ x, a x • basisElement f hf hn x)
  simp only [map_sum, map_smul, basisElement, encode]
  rfl

theorem average_mul (π : Module.End K (algebra f hf hn))
    (a b : algebra f hf hn) :
    average f hf hn π (a * b) = a * average f hf hn π b := by
  obtain ⟨c, rfl⟩ := element_surjective f hf hn a
  rw [element_eq_sum_basis]
  simp only [Finset.sum_mul, Algebra.smul_mul_assoc, map_sum, map_smul,
    average_mul_basis]

/-- The averaged map is linear for the actual algebra action. -/
def averageAlgebraLinear (π : Module.End K (algebra f hf hn)) :
    Module.End (algebra f hf hn) (algebra f hf hn) where
  toFun := average f hf hn π
  map_add' := (average f hf hn π).map_add
  map_smul' a b := average_mul f hf hn π a b

end Feit.TwistedGroupAlgebra
