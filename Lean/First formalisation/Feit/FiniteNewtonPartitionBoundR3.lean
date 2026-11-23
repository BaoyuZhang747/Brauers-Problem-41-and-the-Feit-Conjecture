import Feit.FiniteNewtonDeterminantR3
import Feit.PartitionJordanStringsR3

/-! The actual Jacobi--Trudi determinant of a Young diagram only depends
on positive power sums up to its cardinality. This justifies the finite
degree cutoff in a concrete bounded torus-alphabet construction. The bound
is proved from the positive literal rows, not supplied as an assumption. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteNewtonPartitionBoundR3
open FiniteNewtonDeterminantR3

theorem row_add_height_le (μ : YoungDiagram) (i : Fin (μ.colLen 0)) :
    μ.rowLen i.val + μ.colLen 0 ≤ μ.card + 1 := by
  have hpos (j : Fin (μ.colLen 0)) : 1 ≤ μ.rowLen j.val :=
    PartitionJordanStringsR3.lengths_positive μ j
  have hsum : (∑ j : Fin (μ.colLen 0), μ.rowLen j.val) =
      μ.colLen 0 + ∑ j : Fin (μ.colLen 0), (μ.rowLen j.val - 1) := by
    calc
      _ = ∑ j : Fin (μ.colLen 0), (1 + (μ.rowLen j.val - 1)) := by
        apply Finset.sum_congr rfl
        intro j _
        have := hpos j
        omega
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have hi : μ.rowLen i.val - 1 ≤
      ∑ j : Fin (μ.colLen 0), (μ.rowLen j.val - 1) :=
    Finset.single_le_sum (f := fun j : Fin (μ.colLen 0) => μ.rowLen j.val - 1)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hc : (∑ j : Fin (μ.colLen 0), μ.rowLen j.val) = μ.card :=
    PartitionJordanStringsR3.sum_lengths μ
  have := hpos i
  omega

theorem index_le_card (μ : YoungDiagram) (i j : Fin (μ.colLen 0)) :
    (μ.rowLen i.val : ℤ) - (i.val : ℤ) + (j.val : ℤ) ≤ (μ.card : ℤ) := by
  have hb := row_add_height_le μ i
  have hj := j.isLt
  omega

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Agreement through the actual partition size suffices, irrespective of
all higher powers and of the unused zeroth power. -/
theorem diagramExpression_congr (P Q : ℕ → A) (μ : YoungDiagram)
    (h : ∀ j, 1 ≤ j → j ≤ μ.card → P j = Q j) :
    diagramExpression P μ = diagramExpression Q μ := by
  unfold diagramExpression determinant
  congr 1
  ext i j
  unfold matrix signedComplete
  split_ifs with hnonneg
  · apply complete_congr
    intro k hk hkd
    apply h k hk
    have hb := index_le_card μ i j
    have ht : ((μ.rowLen i.val : ℤ) - (i.val : ℤ) + (j.val : ℤ)).toNat ≤ μ.card := by
      exact Int.toNat_le.mpr (by exact_mod_cast hb)
    exact hkd.trans ht
  · rfl

theorem diagramExpression_cutoff (P : ℕ → A) (μ : YoungDiagram) (b : ℕ)
    (hb : μ.card ≤ b) :
    diagramExpression (fun j => if j ≤ b then P j else 0) μ =
      diagramExpression P μ := by
  apply diagramExpression_congr
  intro j _ hj
  simp only [if_pos (hj.trans hb)]

end Feit.FiniteNewtonPartitionBoundR3
