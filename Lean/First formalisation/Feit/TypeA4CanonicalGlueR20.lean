import Feit.TypeA4PairCartanCertificateR20
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! The literal index-five congruence subgroup in eight integer coordinates.
Its equivalence with Z^8 uses the prescribed glue rows; division by five occurs
only in the inverse and is justified by the subgroup's defining divisibility.
The attachment to the A4 character quotient is separate. -/
namespace Feit.TypeA4CanonicalGlueR20
open scoped BigOperators
open TypeA4PairCartanCertificateR20

def defect (c : Fin 8 → ℤ) : ℤ :=
  c 4 + c 5 + c 6 + c 7 - 2 * (c 0 + c 1 + c 2 + c 3)

theorem defect_eq_sums (c : Fin 8 → ℤ) :
    defect c = (∑ i : Fin 4, c (Fin.natAdd 4 i)) -
      2 * ∑ i : Fin 4, c (Fin.castAdd 4 i) := by
  simp [defect, Fin.sum_univ_succ, Fin.natAdd, Fin.castAdd] <;> ring

theorem defect_add (c d : Fin 8 → ℤ) :
    defect (c + d) = defect c + defect d := by
  simp only [defect, Pi.add_apply]
  ring

theorem defect_neg (c : Fin 8 → ℤ) : defect (-c) = -defect c := by
  simp only [defect, Pi.neg_apply]
  ring

def glue : AddSubgroup (Fin 8 → ℤ) where
  carrier := {c | (5 : ℤ) ∣ defect c}
  zero_mem' := by simp [defect]
  add_mem' := by
    intro c d hc hd
    change (5 : ℤ) ∣ defect (c + d)
    rw [defect_add]
    exact dvd_add hc hd
  neg_mem' := by
    intro c hc
    change (5 : ℤ) ∣ defect (-c)
    rw [defect_neg]
    exact dvd_neg.mpr hc

theorem mem_glue (c : Fin 8 → ℤ) : c ∈ glue ↔ (5 : ℤ) ∣ defect c := Iff.rfl

theorem mem_glue_iff_sums (c : Fin 8 → ℤ) :
    c ∈ glue ↔ (5 : ℤ) ∣ (∑ i : Fin 4, c (Fin.natAdd 4 i)) -
      2 * ∑ i : Fin 4, c (Fin.castAdd 4 i) := by
  rw [mem_glue, defect_eq_sums]

def synthesis (a : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![a 0, a 1, a 2, a 3, a 4, a 5, a 6,
    5 * a 7 + 2 * (a 0 + a 1 + a 2 + a 3) - a 4 - a 5 - a 6]

theorem defect_synthesis (a : Fin 8 → ℤ) : defect (synthesis a) = 5 * a 7 := by
  simp [defect, synthesis] <;> ring

theorem synthesis_mem (a : Fin 8 → ℤ) : synthesis a ∈ glue := by
  change (5 : ℤ) ∣ defect (synthesis a)
  rw [defect_synthesis]
  exact ⟨a 7, rfl⟩

theorem synthesis_add (a b : Fin 8 → ℤ) :
    synthesis (a + b) = synthesis a + synthesis b := by
  funext i
  fin_cases i <;> simp [synthesis] <;> ring

def coefficients (c : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![c 0, c 1, c 2, c 3, c 4, c 5, c 6, defect c / 5]

theorem coefficients_synthesis (a : Fin 8 → ℤ) :
    coefficients (synthesis a) = a := by
  unfold coefficients
  rw [defect_synthesis]
  funext i
  fin_cases i <;> simp [synthesis]

theorem synthesis_coefficients (c : Fin 8 → ℤ) (hc : c ∈ glue) :
    synthesis (coefficients c) = c := by
  have hdiv : (5 : ℤ) * (defect c / 5) = defect c :=
    Int.mul_ediv_cancel' hc
  funext i
  fin_cases i <;> simp [synthesis, coefficients]
  rw [hdiv]
  dsimp only [defect]
  ring

def addEquiv : (Fin 8 → ℤ) ≃+ glue where
  toFun a := ⟨synthesis a, synthesis_mem a⟩
  invFun c := coefficients c.val
  left_inv := coefficients_synthesis
  right_inv c := Subtype.ext (synthesis_coefficients c.val c.property)
  map_add' a b := Subtype.ext (synthesis_add a b)

def intLinearEquiv : (Fin 8 → ℤ) ≃ₗ[ℤ] glue :=
  addEquiv.toIntLinearEquiv

theorem intLinearEquiv_apply (a : Fin 8 → ℤ) :
    (intLinearEquiv a).val = synthesis a := rfl

theorem intLinearEquiv_symm_apply (c : glue) :
    intLinearEquiv.symm c = coefficients c.val := rfl

theorem inverse_first_seven (c : glue) (i : Fin 7) :
    intLinearEquiv.symm c i.castSucc = c.val i.castSucc := by
  fin_cases i <;> rfl

theorem inverse_last (c : glue) :
    intLinearEquiv.symm c 7 = defect c.val / 5 := rfl

theorem synthesis_eq_rows (a : Fin 8 → ℤ) (j : Fin 8) :
    synthesis a j = ∑ i : Fin 8, a i * glueBasisRows i j := by
  fin_cases j <;> simp [synthesis, glueBasisRows, Fin.sum_univ_succ] <;> ring

theorem basis_row (i : Fin 8) :
    (intLinearEquiv (Pi.single i 1)).val = glueBasisRows i := by
  funext j
  rw [intLinearEquiv_apply, synthesis_eq_rows]
  simp [Pi.single_apply]

def weights : Fin 8 → ℤ := ![-2, -2, -2, -2, 1, 1, 1, 1]

theorem basis_row_first_seven (i : Fin 7) :
    (intLinearEquiv (Pi.single i.castSucc 1)).val =
      Pi.single i.castSucc 1 - weights i.castSucc • Pi.single (7 : Fin 8) 1 := by
  rw [basis_row]
  funext j
  fin_cases i <;> fin_cases j <;> decide

theorem basis_row_last :
    (intLinearEquiv (Pi.single (7 : Fin 8) 1)).val =
      (5 : ℤ) • Pi.single (7 : Fin 8) 1 := by
  rw [basis_row]
  funext j
  fin_cases j <;> decide

end Feit.TypeA4CanonicalGlueR20
