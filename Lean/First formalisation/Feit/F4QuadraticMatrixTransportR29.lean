import Feit.F4SqrtTwoCyclotomicFieldR29
import Mathlib.Data.Matrix.Basic

/-! The same involution over Q(sqrt(2)), mapped entrywise to complex
matrices. Every mapped entry is fixed by automorphisms fixing K8. -/
noncomputable section
namespace Feit.F4QuadraticMatrixTransportR29

abbrev quadraticField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {(Real.sqrt 2 : ℂ)}

variable {n : Type*} [Fintype n] [DecidableEq n]

def complexUnit (J : (Matrix n n quadraticField)ˣ) : (Matrix n n ℂ)ˣ :=
  Units.map quadraticField.subtype.mapMatrix.toMonoidHom J

theorem complexUnit_val (J : (Matrix n n quadraticField)ˣ) :
    (complexUnit J).val = J.val.map quadraticField.subtype := rfl

theorem complexUnit_entry (J : (Matrix n n quadraticField)ˣ) (i j : n) :
    (complexUnit J).val i j = (J.val i j : ℂ) := rfl

theorem complexUnit_square (J : (Matrix n n quadraticField)ˣ) (hJ : J ^ 2 = 1) :
    complexUnit J ^ 2 = 1 := by
  change (Units.map quadraticField.subtype.mapMatrix.toMonoidHom J) ^ 2 = 1
  rw [← map_pow, hJ, map_one]

theorem complexUnit_entry_mem (J : (Matrix n n quadraticField)ˣ) (i j : n) :
    (complexUnit J).val i j ∈ cyclotomicField 8 := by
  exact F4SqrtTwoCyclotomicFieldR29.adjoin_sqrt_two_le (J.val i j).property

theorem complexUnit_entry_fixed (J : (Matrix n n quadraticField)ˣ)
    (sig : ℂ ≃+* ℂ) (hfix : ∀ z : ℂ, z ∈ cyclotomicField 8 → sig z = z) :
    ∀ i j : n, sig ((complexUnit J).val i j) = (complexUnit J).val i j := by
  intro i j
  exact hfix _ (complexUnit_entry_mem J i j)

end Feit.F4QuadraticMatrixTransportR29
