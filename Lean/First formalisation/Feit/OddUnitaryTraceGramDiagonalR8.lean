import Feit.OddUnitaryTraceEvaluationR8
import Feit.OddUnitaryOddIndexR8

/-! The literal trace Gram matrix equals the Frobenius-twisted product of
the actual odd-cycle evaluation matrix. The cycle shift is derived from
the doubling permutation, preserving the original basis and embedding. -/

noncomputable section
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.OddUnitaryTraceGramDiagonalR8
open Matrix OddUnitaryTorusFieldR6 OddUnitaryTraceHermitianR6
open OddUnitaryInverseCycleDiagonalizationR7 OddUnitaryOddIndexR8
open MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (r : ℕ) (hr : 0 < r) (ho : Odd r)

local notation "E" => carrier F K L hquad e r

theorem power_modEq (x : E) (a b : ℕ) (hab : Nat.ModEq (2 * r) a b) :
    (x : L) ^ (Nat.card F ^ a) = (x : L) ^ (Nat.card F ^ b) := by
  let f := FiniteFrobeniusFixedFieldR6.frobenius F L
  have hf (j : ℕ) : (f : L → L)^[j] (x : L) = (x : L) ^ (Nat.card F ^ j) := by
    rw [← AlgEquiv.coe_pow]
    exact FiniteFrobeniusFixedFieldR6.frobenius_pow_apply F L j (x : L)
  have hp : Function.IsPeriodicPt (f : L → L) (2 * r) (x : L) := by
    change (f : L → L)^[2 * r] (x : L) = (x : L)
    rw [hf]
    exact pow_card F K L hquad e r x
  calc
    _ = (f : L → L)^[a] (x : L) := (hf a).symm
    _ = (f : L → L)^[a % (2 * r)] (x : L) := (hp.iterate_mod_apply a).symm
    _ = (f : L → L)^[b % (2 * r)] (x : L) := congrArg (fun j => (f : L → L)^[j] (x : L)) hab
    _ = (f : L → L)^[b] (x : L) := hp.iterate_mod_apply b
    _ = _ := hf b

def evaluation (i : Fin r) (x : E) : L :=
  (x : L) ^ (Nat.card F ^ (2 * ((doublePermutation r hr ho).symm i).val))

theorem evaluation_conjugation_rotate (i : Fin r) (x : E) :
    evaluation F K L hquad e r hr ho (finRotate r i) (conjugation F K L hquad e r x) =
      qFrobeniusEquiv F L (evaluation F K L hquad e r hr ho i x) := by
  unfold evaluation
  rw [conjugation_val, ← pow_mul, ← pow_add, qFrobeniusEquiv_apply,
    ← pow_mul, ← pow_succ]
  exact power_modEq F K L hquad e r x _ _ (trace_exponents r hr ho i)

theorem form_evaluation (x y : E) :
    e (form F K L hquad e r x y) = ∑ i : Fin r,
      evaluation F K L hquad e r hr ho i (conjugation F K L hquad e r x) *
        evaluation F K L hquad e r hr ho i y := by
  rw [OddUnitaryTraceEvaluationR8.form_sum F K L hquad e r hr]
  symm
  calc
    _ = ∑ i : Fin r,
        (x : L) ^ (Nat.card F ^ (r + 2 * ((doublePermutation r hr ho).symm i).val)) *
          (y : L) ^ (Nat.card F ^ (2 * ((doublePermutation r hr ho).symm i).val)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [evaluation, conjugation_val, ← pow_mul, ← pow_add]
    _ = _ := Equiv.sum_comp (doublePermutation r hr ho).symm
      (fun j : Fin r => (x : L) ^ (Nat.card F ^ (r + 2 * j.val)) *
        (y : L) ^ (Nat.card F ^ (2 * j.val)))

theorem form_rotated_evaluation (x y : E) :
    e (form F K L hquad e r x y) = ∑ i : Fin r,
      qFrobeniusEquiv F L (evaluation F K L hquad e r hr ho i x) *
        evaluation F K L hquad e r hr ho (finRotate r i) y := by
  rw [form_evaluation F K L hquad e r hr ho]
  calc
    _ = ∑ i : Fin r,
        evaluation F K L hquad e r hr ho (finRotate r i) (conjugation F K L hquad e r x) *
          evaluation F K L hquad e r hr ho (finRotate r i) y :=
      (Equiv.sum_comp (finRotate r) (fun i : Fin r =>
        evaluation F K L hquad e r hr ho i (conjugation F K L hquad e r x) *
          evaluation F K L hquad e r hr ho i y)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [evaluation_conjugation_rotate]

def eigenbasis : GeneralLinearGroup (Fin r) L :=
  permutationUnit L (doublePermutation r hr ho) *
    OddUnitaryRegularDiagonalizationR7.regularConjugator F K L hquad e r hr

theorem eigenbasis_entry (i j : Fin r) :
    (eigenbasis F K L hquad e r hr ho).val i j =
      evaluation F K L hquad e r hr ho i (basis F K L hquad e r hr j) := by
  change (((doublePermutation r hr ho).symm.toPEquiv.toMatrix : Matrix (Fin r) (Fin r) L) *
    (OddUnitaryRegularDiagonalizationR7.regularConjugator F K L hquad e r hr).val) i j = _
  rw [PEquiv.toMatrix_toPEquiv_mul]
  exact OddUnitaryTraceEvaluationR8.regular_entry F K L hquad e r hr _ j

theorem gram_matrix :
    (OddUnitaryTraceGramR6.gram F K L hquad e r hr ho).val.map e =
      ((eigenbasis F K L hquad e r hr ho).val.map (qFrobeniusEquiv F L)).transpose *
        ((permutationUnit L (finRotate r))⁻¹).val *
          (eigenbasis F K L hquad e r hr ho).val := by
  rw [Matrix.mul_assoc, permutationUnit_inv_val]
  change _ = _ * ((finRotate r).toPEquiv.toMatrix * _)
  rw [PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, eigenbasis_entry, OddUnitaryTraceGramR6.gram_entry]
  exact form_rotated_evaluation F K L hquad e r hr ho _ _

end Feit.OddUnitaryTraceGramDiagonalR8
