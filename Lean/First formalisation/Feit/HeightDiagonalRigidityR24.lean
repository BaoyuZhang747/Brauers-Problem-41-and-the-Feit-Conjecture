import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Field.Basic

/-! A strictly height-increasing perturbation of identity that commutes
with a separating diagonal is identity. Repeated heights are allowed;
their entries are already fixed by the supplied strict support. -/
namespace Feit.HeightDiagonalRigidityR24

variable {I L : Type*} [Fintype I] [DecidableEq I] [Field L]

theorem eq_one_of_support_diagonal_commutation
    (h : I → ℤ) (d : ℤ → L) (hd : Function.Injective d)
    (u : (Matrix I I L)ˣ)
    (hu : ∀ a b, h a ≤ h b → u.val a b = (1 : Matrix I I L) a b)
    (hc : Matrix.diagonal (fun a => d (h a)) * u.val =
      u.val * Matrix.diagonal (fun a => d (h a))) : u = 1 := by
  apply Units.ext
  ext a b
  change u.val a b = (1 : Matrix I I L) a b
  by_cases hab : h a ≤ h b
  · exact hu a b hab
  · have hne : a ≠ b := fun he => hab (le_of_eq (congrArg h he))
    have hdne : d (h a) ≠ d (h b) := fun he => hab (le_of_eq (hd he))
    have he := congrArg (fun M : Matrix I I L => M a b) hc
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    have hz : (d (h a) - d (h b)) * u.val a b = 0 := by
      rw [sub_mul, he, mul_comm (u.val a b) (d (h b)), sub_self]
    have hu0 : u.val a b = 0 :=
      (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hdne)
    rw [Matrix.one_apply_ne hne]
    exact hu0

end Feit.HeightDiagonalRigidityR24
