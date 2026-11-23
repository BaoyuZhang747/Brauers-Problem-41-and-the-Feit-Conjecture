import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Ring.Commute
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-! The original parameter arithmetic in ED4-O6, AFTER the actual fixed
A2 plane has been normalized. The two zero-root equations are for b=e1+e2
and alpha2=e2-e3; equality of the three outer simple-root values is the
literal pinned-triality invariance condition. In characteristic two these
equations derive (a^-1,a,a,1) and exact order three for a.

The normalization of the actual root action and identification of these
root values with the original torus parameter remain explicit original
application obligations. The displayed parameter is not a cited input. -/

set_option Elab.async false
namespace Feit.EvenDTrialityA2ParameterCoordinatesR44
open scoped Matrix

variable {K : Type} [Field K] [CharP K 2]

theorem normalized_parameter
    (z : Fin 4 → Kˣ)
    (hb : z 0 * z 1 = 1)
    (hcentral : z 1 * (z 2)⁻¹ = 1)
    (houter13 : z 0 * (z 1)⁻¹ = z 2 * (z 3)⁻¹)
    (houter34 : z 2 * (z 3)⁻¹ = z 2 * z 3)
    (hne : z ≠ fun _ => 1) :
    ∃ a : Kˣ, orderOf a = 3 ∧ z = ![a⁻¹,a,a,1] := by
  have h0 : z 0 = (z 1)⁻¹ := eq_inv_of_mul_eq_one_left hb
  have h2 : z 2 = z 1 := (eq_of_mul_inv_eq_one hcentral).symm
  have hi3 : (z 3)⁻¹ = z 3 := mul_left_cancel houter34
  have hs3 : (z 3) ^ 2 = 1 := by
    calc
      (z 3)^2 = z 3 * z 3 := pow_two _
      _ = z 3 * (z 3)⁻¹ := congrArg (fun x => z 3 * x) hi3.symm
      _ = 1 := mul_inv_cancel _
  have h3 : z 3 = 1 := by
    apply Units.ext
    change (z 3 : K) = 1
    have hs : (z 3 : K)^2 = 1 := congrArg (fun u : Kˣ => (u : K)) hs3
    rcases sq_eq_one_iff.mp hs with h | h
    · exact h
    · simpa only [CharTwo.neg_eq] using h
  have hc : (z 1)⁻¹ * (z 1)⁻¹ = z 1 := by
    simpa only [h0,h2,h3,inv_one,mul_one] using houter13
  have hp : (z 1)^3 = 1 := by
    calc
      (z 1)^3 = (z 1 * z 1) * z 1 := by simp [pow_succ,pow_two]
      _ = (z 1 * z 1) * ((z 1)⁻¹ * (z 1)⁻¹) :=
        congrArg (fun x => (z 1 * z 1) * x) hc.symm
      _ = 1 := by group
  have hform : z = ![(z 1)⁻¹,z 1,z 1,1] := by
    ext i
    fin_cases i <;> simp [h0,h2,h3]
  have hne1 : z 1 ≠ 1 := by
    intro h
    apply hne
    rw [hform,h]
    ext i
    fin_cases i <;> simp
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨z 1, orderOf_eq_prime hp hne1, hform⟩

end Feit.EvenDTrialityA2ParameterCoordinatesR44
