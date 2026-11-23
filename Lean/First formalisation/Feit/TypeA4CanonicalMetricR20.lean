import Feit.TypeA4PairCartanCertificateR20
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The rational form in the original two blocks of four integer coordinates.
The checked integer certificate computes its values on the prescribed E8 rows.
Attachment to the original character quotient is a separate theorem. -/
namespace Feit.TypeA4CanonicalMetricR20
open scoped BigOperators
open TypeA4PairCartanCertificateR20

def form (c d : Fin 8 → ℤ) : ℚ :=
  ((∑ i : Fin 4, (c (Fin.castAdd 4 i) : ℚ) * (d (Fin.castAdd 4 i) : ℚ)) -
    (∑ i : Fin 4, (c (Fin.castAdd 4 i) : ℚ)) *
      (∑ i : Fin 4, (d (Fin.castAdd 4 i) : ℚ)) / 5) +
  ((∑ i : Fin 4, (c (Fin.natAdd 4 i) : ℚ) * (d (Fin.natAdd 4 i) : ℚ)) -
    (∑ i : Fin 4, (c (Fin.natAdd 4 i) : ℚ)) *
      (∑ i : Fin 4, (d (Fin.natAdd 4 i) : ℚ)) / 5)

theorem five_mul_form (c d : Fin 8 → ℤ) :
    5 * form c d =
      ∑ i, ∑ j, (c i : ℚ) * (scaledMetric i j : ℚ) * (d j : ℚ) := by
  simp [form, scaledMetric, Fin.sum_univ_succ, Fin.castAdd, Fin.natAdd]
  <;> ring

theorem canonical_rows_gram (i j : Fin 8) :
    form (canonicalRows i) (canonicalRows j) = (CartanMatrix.E₈ i j : ℚ) := by
  have h : (∑ a, ∑ b, (canonicalRows i a : ℚ) *
      (scaledMetric a b : ℚ) * (canonicalRows j b : ℚ)) =
      5 * (CartanMatrix.E₈ i j : ℚ) := by
    exact_mod_cast canonical_gram i j
  rw [← five_mul_form] at h
  linarith

end Feit.TypeA4CanonicalMetricR20
