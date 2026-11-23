import Feit.CentralCocycleExtension
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# A common finite coefficient group for two torsion-valued factors

The common exponent is an explicit finite product of the two sets of orders.
This supplies the actual finite group mu in `exc:virtual-projective` once
the operator argument has proved that the factor values have finite order.
No assertion that arbitrary factors have finite order is made here.
-/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteCocycleCoefficients

variable {E : Type*} [Finite E]
local instance coefficientIndexFintype : Fintype E := Fintype.ofFinite E

def exponent (α β : E → E → ℂˣ) : ℕ :=
  ∏ p : E × E, orderOf (α p.1 p.2) * orderOf (β p.1 p.2)

theorem exponent_pos (α β : E → E → ℂˣ)
    (hα : ∀ x y, IsOfFinOrder (α x y)) (hβ : ∀ x y, IsOfFinOrder (β x y)) :
    0 < exponent α β := by
  apply Finset.prod_pos
  intro p _
  exact Nat.mul_pos (hα p.1 p.2).orderOf_pos (hβ p.1 p.2).orderOf_pos

theorem first_order_dvd (α β : E → E → ℂˣ) (x y : E) : orderOf (α x y) ∣ exponent α β := by
  exact (show orderOf (α x y) ∣ orderOf (α x y) * orderOf (β x y) from ⟨_, rfl⟩).trans
    (Finset.dvd_prod_of_mem (fun p : E × E => orderOf (α p.1 p.2) * orderOf (β p.1 p.2))
      (Finset.mem_univ (x, y)))

theorem second_order_dvd (α β : E → E → ℂˣ) (x y : E) : orderOf (β x y) ∣ exponent α β := by
  exact (show orderOf (β x y) ∣ orderOf (α x y) * orderOf (β x y) from ⟨_, mul_comm _ _⟩).trans
    (Finset.dvd_prod_of_mem (fun p : E × E => orderOf (α p.1 p.2) * orderOf (β p.1 p.2))
      (Finset.mem_univ (x, y)))

theorem first_mem (α β : E → E → ℂˣ) (x y : E) :
    α x y ∈ rootsOfUnity (exponent α β) ℂ :=
  (mem_rootsOfUnity _ _).mpr (orderOf_dvd_iff_pow_eq_one.mp (first_order_dvd α β x y))

theorem second_mem (α β : E → E → ℂˣ) (x y : E) :
    β x y ∈ rootsOfUnity (exponent α β) ℂ :=
  (mem_rootsOfUnity _ _).mpr (orderOf_dvd_iff_pow_eq_one.mp (second_order_dvd α β x y))

abbrev Coefficients (α β : E → E → ℂˣ) := rootsOfUnity (exponent α β) ℂ

theorem coefficients_finite (α β : E → E → ℂˣ)
    (hα : ∀ x y, IsOfFinOrder (α x y)) (hβ : ∀ x y, IsOfFinOrder (β x y)) :
    Finite (Coefficients α β) := by
  letI : NeZero (exponent α β) := ⟨(exponent_pos α β hα hβ).ne'⟩
  infer_instance

theorem exists_common_exponent (α β : E → E → ℂˣ)
    (hα : ∀ x y, IsOfFinOrder (α x y)) (hβ : ∀ x y, IsOfFinOrder (β x y)) :
    ∃ n : ℕ, 0 < n ∧ (∀ x y, α x y ∈ rootsOfUnity n ℂ) ∧
      (∀ x y, β x y ∈ rootsOfUnity n ℂ) :=
  ⟨exponent α β, exponent_pos α β hα hβ, first_mem α β, second_mem α β⟩

section Cocycles
variable [Group E]

/-- Restriction to an actual roots-of-unity subgroup preserves all cocycle laws. -/
def restrict (α : NormalizedCentralCocycle E ℂˣ) (n : ℕ)
    (hα : ∀ x y, α x y ∈ rootsOfUnity n ℂ) :
    NormalizedCentralCocycle E (rootsOfUnity n ℂ) where
  toFun x y := ⟨α x y, hα x y⟩
  one_left x := Subtype.ext (α.one_left x)
  one_right x := Subtype.ext (α.one_right x)
  cocycle x y z := Subtype.ext (α.cocycle x y z)

@[simp] theorem restrict_coe (α : NormalizedCentralCocycle E ℂˣ) (n : ℕ)
    (hα : ∀ x y, α x y ∈ rootsOfUnity n ℂ) (x y : E) :
    (restrict α n hα x y : ℂˣ) = α x y := rfl

def first (α β : NormalizedCentralCocycle E ℂˣ) :
    NormalizedCentralCocycle E (Coefficients α β) := restrict α _ (first_mem α β)

def second (α β : NormalizedCentralCocycle E ℂˣ) :
    NormalizedCentralCocycle E (Coefficients α β) := restrict β _ (second_mem α β)

@[simp] theorem first_coe (α β : NormalizedCentralCocycle E ℂˣ) (x y : E) :
    (first α β x y : ℂˣ) = α x y := rfl

@[simp] theorem second_coe (α β : NormalizedCentralCocycle E ℂˣ) (x y : E) :
    (second α β x y : ℂˣ) = β x y := rfl

end Cocycles
end Feit.FiniteCocycleCoefficients
