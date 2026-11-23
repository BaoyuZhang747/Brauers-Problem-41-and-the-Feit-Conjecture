import Feit.FiniteFrobeniusPowerTransformR3
import Feit.PartitionShapeEquivalenceR3

/-! The degree-n Green numerator uses only the actual scalar tori T_r for
1 <= r <= n. This is proved from the Young diagram's positive rows, not
assumed as a stability property of an abstract symmetric-function family. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteGreenNumeratorBoundsR3
open FiniteNewtonDeterminantR3 PartitionShapeEquivalenceR3
open FiniteFrobeniusPowerTransformR3 FiniteScalarFrobeniusOrbitsR3

theorem row_plus_height_le (μ : YoungDiagram) (i : Fin (μ.colLen 0)) :
    μ.rowLen i.val + μ.colLen 0 ≤ μ.card + 1 := by
  have hp (j : Fin (μ.colLen 0)) : 1 ≤ μ.rowLen j.val := by
    exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr j.isLt)
  have hs : (Finset.univ.erase i).card ≤
      ∑ j ∈ Finset.univ.erase i, μ.rowLen j.val := by
    calc
      (Finset.univ.erase i).card = ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hp j)
  have he := Finset.sum_erase_add Finset.univ (fun j : Fin (μ.colLen 0) => μ.rowLen j.val)
    (Finset.mem_univ i)
  rw [sum_padded_rows μ (μ.colLen 0) le_rfl] at he
  have hc : (Finset.univ.erase i).card + 1 = μ.colLen 0 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_erase_add_one (Finset.mem_univ i)
  omega

theorem signed_index_le (μ : YoungDiagram) (i j : Fin (μ.colLen 0)) :
    (μ.rowLen i.val : ℤ) - i.val + j.val ≤ (μ.card : ℤ) := by
  have h := row_plus_height_le μ i
  have hj := j.isLt
  omega

theorem index_toNat_le (μ : YoungDiagram) (i j : Fin (μ.colLen 0)) :
    ((μ.rowLen i.val : ℤ) - i.val + j.val).toNat ≤ μ.card := by
  have h := signed_index_le μ i j
  omega

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem diagramExpression_congr (P Q : ℕ → A) (μ : YoungDiagram)
    (h : ∀ r, 1 ≤ r → r ≤ μ.card → P r = Q r) :
    diagramExpression P μ = diagramExpression Q μ := by
  apply congrArg Matrix.det
  funext i j
  change signedComplete P _ = signedComplete Q _
  unfold signedComplete
  split_ifs
  · apply complete_congr
    intro r hr hrn
    exact h r hr (hrn.trans (index_toNat_le μ i j))
  · rfl

section Actual
variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

def linearReferencePower (n r : ℕ) :
    MvPolynomial (LinearOrbits F L n × Fin n) ℚ :=
  if h : 0 < r ∧ r ≤ n then linearPointSum F L n r h.1 h.2 else 0

def unitaryReferencePower (n r : ℕ) :
    MvPolynomial (UnitaryOrbits F L n × Fin n) ℚ :=
  if h : 0 < r ∧ r ≤ n then unitaryPointSum F L n r h.1 h.2 else 0

theorem linearExpression_eq_reference (n : ℕ) (lam : YoungDiagram) (hcard : lam.card = n) :
    linearExpression F L n lam =
      diagramExpression (linearReferencePower F L n) lam.transpose := by
  apply diagramExpression_congr
  intro r hr hrn
  have hb : 0 < r ∧ r ≤ n := by rw [card_transpose, hcard] at hrn; omega
  rw [linearReferencePower, dif_pos hb, linearPointSum_eq_transformedPower]

theorem unitaryExpression_eq_reference (n : ℕ) (lam : YoungDiagram) (hcard : lam.card = n) :
    FiniteScalarFrobeniusOrbitsR3.unitaryExpression F L n lam =
      (-1 : ℚ) ^ (n / 2 + FiniteGreenAlphabetR3.partitionStatistic lam.transpose) •
        diagramExpression (unitaryReferencePower F L n) lam.transpose := by
  apply congrArg (fun x => (-1 : ℚ) ^
    (n / 2 + FiniteGreenAlphabetR3.partitionStatistic lam.transpose) • x)
  apply diagramExpression_congr
  intro r hr hrn
  have hb : 0 < r ∧ r ≤ n := by rw [card_transpose, hcard] at hrn; omega
  rw [unitaryReferencePower, dif_pos hb, unitaryPointSum_eq_transformedPower]

end Actual
end Feit.FiniteGreenNumeratorBoundsR3
