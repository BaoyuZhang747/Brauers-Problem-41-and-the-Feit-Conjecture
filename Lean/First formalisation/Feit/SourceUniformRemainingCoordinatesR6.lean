import Feit.StaircaseRemainingThetaCoordinatesR6
import Feit.SourceUniformAllocationShapesR6

/-! The remaining-factor allocation sum at the actual uniform scalar-fiber
partition. Both its target partition and its homogeneous degree are derived
from the original string family. The final GL/GU specializations use the
original same-psi support and its proved sum of orbit degrees. This is an
actual Schur-transpose coefficient calculation; the full two-alphabet
character numerator and the chosen-factor calculation are separate joins. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUniformRemainingCoordinatesR6
open StaircaseYoungDiagramsR2 StaircaseRemainingThetaCoordinatesR6
open StaircaseAllocationCoordinateSumR6 SourceUniformAllocationShapesR6
open PartitionShapeEquivalenceR3 PartitionJordanStringsR3
open FiniteHomogeneousSymmetricR3 FiniteSchurMonomialSupportR6
open CenteredUnipotentCharacterValuesR2 CenteredScalarFiberCoordinatesR5
open CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3
open OrdinaryUniformTorusLabelR6 CenteredThetaFunctionalComparisonR6

variable {O : Type*} [Fintype O] [DecidableEq O]
  (w : O → ℕ) (k a n : ℕ) (hk : 0 < k) (ha : 2 ≤ a)
  (hw : (∑ o, w o) = k) (hsize : rank k a ≤ n)

include hk hsize in
theorem staircase_card_le : (staircase a).card ≤ n := by
  apply le_trans _ hsize
  change (staircase a).card ≤ k * (staircase a).card
  simpa only [one_mul] using Nat.mul_le_mul_right (staircase a).card (show 1 ≤ k from hk)

include hk hsize in
theorem height_le : a ≤ n := by
  have hh : (staircase a).colLen 0 = a := by
    rw [← YoungDiagram.rowLen_transpose, staircase_transpose, staircase_rowLen, Nat.sub_zero]
  exact (hh ▸ colLen_le_card (staircase a) 0).trans (staircase_card_le k a n hk hsize)

variable (b : Weight (color (uniformLengths k a) (shortest a (by omega)))) (hb0 : b.val = 0)

include hw hb0 in
theorem actual_target :
    diagram (weightedShape w (fun _ => (residual a).transpose.card)
      (fun _ => StaircaseAllocationCoordinatesR6.transposeShape (residual a) (residual_le a)
        (height_le k a n hk hsize))) =
      (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
        (fun s => Nat.mul_pos hk (Nat.sub_pos_of_lt s.isLt))
        (shortest a (by omega)) b).val := by
  exact weighted_residual_actual w k a n hw (height_le k a n hk hsize) ha hk b hb0

include hk hw hsize hb0 in
theorem actual_degree : remainingDegree a w =
    ∑ s, fiberLengths (uniformLengths k a) (shortest a (by omega)) b s := by
  exact (diagram_card (weightedShape w (fun _ => (residual a).transpose.card)
    (fun _ => StaircaseAllocationCoordinatesR6.transposeShape (residual a) (residual_le a)
      (height_le k a n hk hsize)))).symm.trans
    ((congrArg YoungDiagram.card (actual_target w k a n hk ha hw hsize b hb0)).trans
      (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
        (fun s => Nat.mul_pos hk (Nat.sub_pos_of_lt s.isLt)) (shortest a (by omega)) b).property)

include hw hsize in
theorem remaining_degree_le : remainingDegree a w ≤ n := by
  unfold remainingDegree
  rw [← Finset.sum_mul, hw, card_transpose]
  exact (Nat.mul_le_mul_left k (Finset.card_le_card (residual_le a))).trans hsize

include hk hw hsize hb0 in
theorem actual_degree_le :
    (∑ s, fiberLengths (uniformLengths k a) (shortest a (by omega)) b s) ≤ n := by
  rw [← actual_degree w k a n hk ha hw hsize b hb0]
  exact remaining_degree_le w k a n hw hsize

def fiberVector (s : BudgetChoices w a) :
    space ℂ n (∑ t, fiberLengths (uniformLengths k a) (shortest a (by omega)) b t) :=
  SupportedSingleAlphabetR6.castSpace n (actual_degree w k a n hk ha hw hsize b hb0)
    (remainingVector n a w (by omega) (staircase_card_le k a n hk hsize) s)

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)

include hdual in
theorem fiberVector_val (hwpos : ∀ o, 0 < w o) (s : BudgetChoices w a) :
    (fiberVector w k a n hk ha hw hsize b hb0 s).val =
      ∏ o, FiniteNewtonDeterminantR3.diagramExpression
        (fun j => (-1:ℂ)^(w o*j-1) • MvPolynomial.psum (Fin n) ℂ (w o*j))
        (StaircaseSubsetDiagramsR6.stripDiagram a (s.val o)) := by
  rw [fiberVector, SupportedSingleAlphabetR6.castSpace_val, remainingVector,
    FiniteSignedProductVectorR6.castVector_val _ _ _ _ _ _ _ hdual hwpos]
  simp only [stripShape, YoungDiagram.transpose_transpose]

include homega hdual hmon in
theorem weighted_fiber_sum (hwpos : ∀ o, 0 < w o) (q : ℤ) (c : BudgetChoices w a → ℂ) :
    (∑ s : BudgetChoices w a, c s *
      transposeCoefficient h hb ht q n _ (actual_degree_le w k a n hk ha hw hsize b hb0)
        (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
          (fun s => Nat.mul_pos hk (Nat.sub_pos_of_lt s.isLt)) (shortest a (by omega)) b)
        (fiberVector w k a n hk ha hw hsize b hb0 s)) =
      c (lastBudgetChoice w (by omega)) := by
  exact weighted_remaining_sum_cast n a w hwpos (height_le k a n hk hsize) (by omega)
    (staircase_card_le k a n hk hsize) h hb ht homega hdual hmon _
    (actual_degree w k a n hk ha hw hsize b hb0)
    (actual_degree_le w k a n hk ha hw hsize b hb0) _
    (actual_target w k a n hk ha hw hsize b hb0) q c

section Source
open OrdinaryUniformRootCosetR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 FiniteDualSupportAdamsR6
variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 2 ≤ a) (n : ℕ) (hsize : rank k a ≤ n)
  (b : Weight (color (uniformLengths k a) (shortest a (by omega)))) (hb0 : b.val = 0)

include homega hdual hmon in
theorem linear_weighted_fiber_sum (hstable : Stable (scalarFrobenius F L) k lam)
    (q : ℤ)
    (c : BudgetChoices (supportDegree (scalarFrobenius F L) (rank k a).factorial (rank k a)
      (linearDualLabel F L p ψ k hkp lam a (by omega) hstable)) a → ℂ) :
    let w := supportDegree (scalarFrobenius F L) (rank k a).factorial (rank k a)
      (linearDualLabel F L p ψ k hkp lam a (by omega) hstable)
    let hw := SourceUniformDualSupportR6.linear_support_degree F L p ψ k hkp lam a (by omega) hstable
    (∑ s : BudgetChoices w a, c s *
      transposeCoefficient h hb ht q n _ (actual_degree_le w k a n (NeZero.pos k) ha hw hsize b hb0)
        (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
          (fun s => Nat.mul_pos (NeZero.pos k) (Nat.sub_pos_of_lt s.isLt)) (shortest a (by omega)) b)
        (fiberVector w k a n (NeZero.pos k) ha hw hsize b hb0 s)) =
      c (lastBudgetChoice w (by omega)) := by
  dsimp only
  let label := linearDualLabel F L p ψ k hkp lam a (by omega) hstable
  let w := supportDegree (scalarFrobenius F L) (rank k a).factorial (rank k a) label
  have hwpos : ∀ o : Support (scalarFrobenius F L) (rank k a).factorial (rank k a) label,
      0 < w o := supportDegree_pos (scalarFrobenius F L) (rank k a).factorial (rank k a) label
  exact weighted_fiber_sum w k a n (NeZero.pos k) ha
    (SourceUniformDualSupportR6.linear_support_degree F L p ψ k hkp lam a (by omega) hstable)
    hsize b hb0 h hb ht homega hdual hmon hwpos q c

include homega hdual hmon in
theorem unitary_weighted_fiber_sum (hstable : Stable (inverseFrobenius F L) k lam)
    (q : ℤ)
    (c : BudgetChoices (supportDegree (inverseFrobenius F L) (rank k a).factorial (rank k a)
      (unitaryDualLabel F L p ψ k hkp lam a (by omega) hstable)) a → ℂ) :
    let w := supportDegree (inverseFrobenius F L) (rank k a).factorial (rank k a)
      (unitaryDualLabel F L p ψ k hkp lam a (by omega) hstable)
    let hw := SourceUniformDualSupportR6.unitary_support_degree F L p ψ k hkp lam a (by omega) hstable
    (∑ s : BudgetChoices w a, c s *
      transposeCoefficient h hb ht q n _ (actual_degree_le w k a n (NeZero.pos k) ha hw hsize b hb0)
        (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
          (fun s => Nat.mul_pos (NeZero.pos k) (Nat.sub_pos_of_lt s.isLt)) (shortest a (by omega)) b)
        (fiberVector w k a n (NeZero.pos k) ha hw hsize b hb0 s)) =
      c (lastBudgetChoice w (by omega)) := by
  dsimp only
  let label := unitaryDualLabel F L p ψ k hkp lam a (by omega) hstable
  let w := supportDegree (inverseFrobenius F L) (rank k a).factorial (rank k a) label
  have hwpos : ∀ o : Support (inverseFrobenius F L) (rank k a).factorial (rank k a) label,
      0 < w o := supportDegree_pos (inverseFrobenius F L) (rank k a).factorial (rank k a) label
  exact weighted_fiber_sum w k a n (NeZero.pos k) ha
    (SourceUniformDualSupportR6.unitary_support_degree F L p ψ k hkp lam a (by omega) hstable)
    hsize b hb0 h hb ht homega hdual hmon hwpos q c

end Source
end Feit.SourceUniformRemainingCoordinatesR6
