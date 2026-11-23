import Feit.FiniteFrobeniusRegularDiagonalizationR7
import Feit.MatrixPermutationConjugationR3
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The actual regular evaluation matrix has the cyclic Frobenius cocycle.
This determines the torus permutation from the constructed eigenbasis,
rather than supplying a rational-torus coordinate compatibility. -/

noncomputable section
open scoped Classical
namespace Feit.FiniteRegularFrobeniusCocycleR7
open Matrix FiniteFrobeniusFixedFieldR6 FiniteFrobeniusRegularDiagonalizationR7
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (r : ℕ) (hr : 0 < r)

include hr in
theorem rotate_power (x : field F L r) (i : Fin r) :
    qFrobeniusEquiv F L ((x : L) ^ (Nat.card F ^ i.val)) =
      (x : L) ^ (Nat.card F ^ (finRotate r i).val) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [qFrobeniusEquiv_apply]
  by_cases hi : i = Fin.last r
  · subst i
    rw [finRotate_last]
    simp only [Fin.val_last, Fin.val_zero, pow_zero, pow_one]
    rw [← pow_mul, ← pow_succ]
    exact (mem_field_iff F L (r + 1) (x : L)).mp x.property
  · rw [coe_finRotate_of_ne_last hi, pow_succ, pow_mul]

theorem conjugator_frobenius :
    coefficients (qFrobeniusEquiv F L) (conjugator F L r hr) =
      (permutationUnit L (finRotate r))⁻¹ * conjugator F L r hr := by
  apply Units.ext
  change (conjugator F L r hr).val.map (qFrobeniusEquiv F L) =
    (finRotate r).toPEquiv.toMatrix * (conjugator F L r hr).val
  rw [PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  change qFrobeniusEquiv F L ((conjugator F L r hr).val i j) =
    (conjugator F L r hr).val (finRotate r i) j
  rw [conjugator_entry, conjugator_entry]
  exact rotate_power F L r hr (basis F L r hr j) i

theorem primal_cocycle :
    (primalConjugator F L r hr)⁻¹ *
      coefficients (qFrobeniusEquiv F L) (primalConjugator F L r hr) =
        permutationUnit L (finRotate r) := by
  unfold primalConjugator
  rw [inv_inv, map_inv, conjugator_frobenius, _root_.mul_inv_rev, inv_inv]
  group

end Feit.FiniteRegularFrobeniusCocycleR7
