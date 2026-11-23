import Feit.YoungDiagramDominoLegR6
import Feit.FiniteGreenAlphabetR3
import Feit.PartitionJordanStringsR3

/-! The exact canonical GU diagram sign under a literal removable domino.
The partition statistic is expressed as a sum over actual cells; horizontal
and vertical removal then give the sign by arithmetic. This does not identify
the statistic with the degree of a published unipotent generic-degree
polynomial, and asserts no HC or Jordan comparison. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.YoungDiagramDominoStatisticR6
open FiniteGreenAlphabetR3 PartitionJordanStringsR3
open YoungDiagramRemovableDominoR6 YoungDiagramDominoLegR6

theorem statistic_cells (mu : YoungDiagram) :
    partitionStatistic mu = ∑ c ∈ mu.cells, c.1 := by
  calc
    partitionStatistic mu = ∑ x : CenteredJordanSumR2.Index (lengths mu), x.1.val := by
      rw [partitionStatistic, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      change i.val * mu.rowLen i.val = ∑ _j : Fin (mu.rowLen i.val), i.val
      simp [Nat.mul_comm]
    _ = ∑ c : mu.cells, c.val.1 :=
      Equiv.sum_comp (cellsEquiv mu) (fun c : mu.cells => c.val.1)
    _ = ∑ c ∈ mu.cells, c.1 := Finset.sum_coe_sort mu.cells Prod.fst

theorem statistic_transpose_cells (mu : YoungDiagram) :
    partitionStatistic mu.transpose = ∑ c ∈ mu.cells, c.2 := by
  rw [statistic_cells]
  simp only [YoungDiagram.transpose, Equiv.finsetCongr_apply, Finset.sum_map,
    Equiv.toEmbedding_apply, Equiv.prodComm_apply, Prod.fst_swap]

theorem statistic_transpose_add_removed {Lambda mu : YoungDiagram} (hsub : mu ≤ Lambda) :
    partitionStatistic Lambda.transpose = partitionStatistic mu.transpose +
      ∑ c ∈ Lambda.cells \ mu.cells, c.2 := by
  rw [statistic_transpose_cells, statistic_transpose_cells]
  exact (Finset.sum_sdiff hsub).symm.trans (Nat.add_comm _ _)

theorem horizontal_statistic {Lambda mu : YoungDiagram} (hsub : mu ≤ Lambda)
    (i j : ℕ) (he : Lambda.cells \ mu.cells = {(i,j),(i,j+1)}) :
    partitionStatistic Lambda.transpose = partitionStatistic mu.transpose + (2*j+1) := by
  rw [statistic_transpose_add_removed hsub, he]
  simp only [Finset.sum_pair (by simp : (i,j) ≠ (i,j+1))]
  omega

theorem vertical_statistic {Lambda mu : YoungDiagram} (hsub : mu ≤ Lambda)
    (i j : ℕ) (he : Lambda.cells \ mu.cells = {(i,j),(i+1,j)}) :
    partitionStatistic Lambda.transpose = partitionStatistic mu.transpose + 2*j := by
  rw [statistic_transpose_add_removed hsub, he]
  simp only [Finset.sum_pair (by simp : (i,j) ≠ (i+1,j))]
  omega

/-- The literal sign occurring in the existing canonical GU numerator. -/
def sign (R : Type*) [Ring R] (mu : YoungDiagram) : R :=
  (-1:R)^(mu.card/2 + partitionStatistic mu.transpose)

theorem sign_domino (R : Type*) [Ring R] {Lambda mu : YoungDiagram}
    (hdom : RemovableDomino Lambda mu) :
    sign R Lambda = sign R mu * (-1:R)^leg Lambda mu := by
  have hcard := hdom.card_add_two
  have hhalf : Lambda.card/2 = mu.card/2+1 := by omega
  obtain ⟨hsub,i,j,hh|hv⟩ := hdom
  · rw [leg_horizontal Lambda mu i j hh, pow_zero, mul_one]
    unfold sign
    rw [horizontal_statistic hsub i j hh, hhalf]
    have he : mu.card/2+1+(partitionStatistic mu.transpose+(2*j+1)) =
        (mu.card/2+partitionStatistic mu.transpose)+2*(j+1) := by omega
    rw [he, pow_add, pow_mul]
    simp
  · rw [leg_vertical Lambda mu i j hv, pow_one]
    unfold sign
    rw [vertical_statistic hsub i j hv, hhalf]
    have he : mu.card/2+1+(partitionStatistic mu.transpose+2*j) =
        (mu.card/2+partitionStatistic mu.transpose)+2*j+1 := by omega
    rw [he, pow_add, pow_add, pow_mul]
    simp

theorem sign_domino_transpose_leg (R : Type*) [Ring R] {Lambda mu : YoungDiagram}
    (hdom : RemovableDomino Lambda mu) :
    sign R Lambda = -(sign R mu * (-1:R)^leg Lambda.transpose mu.transpose) := by
  rw [sign_transpose R hdom, mul_neg, neg_neg]
  exact sign_domino R hdom

end Feit.YoungDiagramDominoStatisticR6
