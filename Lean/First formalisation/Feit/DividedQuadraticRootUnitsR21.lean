import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Module

/-! The divided quadratic polynomial is an additive one-parameter group
under its explicit multiplication identities. No inverse of two is used,
so this applies in characteristic two as well. Concrete root operators and
injectivity are separate obligations. -/

namespace Feit.DividedQuadraticRootUnitsR21

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
  (E D : A)

def value (t : k) : A := 1 + t • E + t ^ 2 • D

theorem value_zero : value E D (0 : k) = 1 := by
  simp [value]

variable (hEE : E * E = (2 : k) • D)
  (hED : E * D = 0) (hDE : D * E = 0) (hDD : D * D = 0)

include hEE hED hDE hDD in
theorem value_mul (s t : k) :
    value E D s * value E D t = value E D (s + t) := by
  simp only [value, mul_add, add_mul, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, hEE, hED, hDE, hDD, smul_zero, add_zero]
  module

def unit (t : k) : Aˣ where
  val := value E D t
  inv := value E D (-t)
  val_inv := by
    rw [value_mul E D hEE hED hDE hDD, add_neg_cancel, value_zero]
  inv_val := by
    rw [value_mul E D hEE hED hDE hDD, neg_add_cancel, value_zero]

theorem unit_val (t : k) :
    (unit E D hEE hED hDE hDD t).val = 1 + t • E + t ^ 2 • D := rfl

theorem unit_inv (t : k) :
    (unit E D hEE hED hDE hDD t).inv = 1 + (-t) • E + (-t) ^ 2 • D := rfl

def hom : Multiplicative k →* Aˣ where
  toFun t := unit E D hEE hED hDE hDD t.toAdd
  map_one' := by
    apply Units.ext
    exact value_zero E D
  map_mul' s t := by
    apply Units.ext
    exact (value_mul E D hEE hED hDE hDD s.toAdd t.toAdd).symm

theorem hom_val (t : k) :
    (hom E D hEE hED hDE hDD (Multiplicative.ofAdd t)).val =
      1 + t • E + t ^ 2 • D := rfl

theorem hom_inv (t : k) :
    (hom E D hEE hED hDE hDD (Multiplicative.ofAdd t)).inv =
      1 + (-t) • E + (-t) ^ 2 • D := rfl

end Feit.DividedQuadraticRootUnitsR21
