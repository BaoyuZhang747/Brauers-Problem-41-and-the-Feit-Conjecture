import Feit.FiniteSchurOmegaFieldR6
import Feit.FiniteSchurTransposeDegreeCastR6
import Feit.StaircaseAllocationCoordinateSumR6

/-! Actual remaining-factor transpose coordinates of every staircase
allocation. The local signed Newton vector is sent by the proved omega map
to the exact Schur product used by the full allocation-coordinate theorem.
The whole budget sum therefore has its proved last-row survivor. Chosen
factor scalar weights remain arbitrary here; raw one-letter evaluation is
not identified with a theta functional. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.StaircaseRemainingThetaCoordinatesR6
open FiniteHomogeneousSymmetricR3 PartitionShapeEquivalenceR3 PartitionJordanStringsR3
open StaircaseYoungDiagramsR2 StaircaseSubsetDiagramsR6 StaircaseAdamsProductR6
open StaircaseAllocationCoordinatesR6 StaircaseNewtonAllocationCoordinatesR6
open StaircaseAllocationCoordinateSumR6 FiniteSchurAdamsCoordinatesR6
open FiniteSchurOmegaFieldR6 FiniteSignedProductVectorR6
open CenteredThetaFunctionalComparisonR6

variable {O : Type*} [Fintype O] [DecidableEq O]
  (n a : ℕ) (w : O → ℕ) (hw : ∀ o, 0 < w o)
  (hn : a ≤ n) (ha : 0 < a) (hcard : (staircase a).card ≤ n)

def stripShape (s : BudgetChoices w a) (o : O) : YoungDiagram :=
  (stripDiagram a (s.val o)).transpose.transpose

include hcard in
theorem strip_card_le (s : BudgetChoices w a) (o : O) :
    (stripShape a w s o).card ≤ n := by
  change (stripDiagram a (s.val o)).transpose.transpose.card ≤ n
  rw [YoungDiagram.transpose_transpose]
  exact (Finset.card_le_card (stripDiagram_le a (s.val o))).trans hcard

def remainingDegree : ℕ := ∑ o, w o*(residual a).transpose.card

include ha in
theorem allocation_degree (s : BudgetChoices w a) :
    (∑ o, w o*(stripShape a w s o).card) = remainingDegree a w :=
  weighted_degree_eq_residual w (fun o => (stripDiagram a (s.val o)).transpose)
    (fun o => transpose_le_staircase (stripDiagram_le a (s.val o))) ha
    (transposed_strip_budget w s.val s.property)

def remainingVector (s : BudgetChoices w a) : space ℂ n (remainingDegree a w) :=
  castVector ℂ n w (stripShape a w s) (strip_card_le n a w hcard s)
    (remainingDegree a w) (allocation_degree a w ha s)

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hdn : remainingDegree a w ≤ n)
  (target : PartitionOf (remainingDegree a w))
  (htarget : PartitionShapeEquivalenceR3.diagram
    (FiniteSchurMonomialSupportR6.weightedShape w (fun _ => (residual a).transpose.card)
      (fun _ => StaircaseAllocationCoordinatesR6.transposeShape (residual a) (residual_le a) hn)) =
    target.val)

include hw homega hdual htarget in
theorem remaining_coordinate (s : BudgetChoices w a) (q : ℤ) :
    transposeCoefficient h hb ht q n (remainingDegree a w) hdn target
      (remainingVector n a w ha hcard s) =
      newtonCoefficient w s.val hn ha s.property ℂ h hb (integralEvaluation q) := by
  have htarget_s : diagram (targetShape w
      (fun o => (stripDiagram a (s.val o)).transpose)
      (fun o => transpose_le_staircase (stripDiagram_le a (s.val o))) hn ha
      (transposed_strip_budget w s.val s.property)) = target.val := by
    unfold targetShape
    rw [diagram_cast]
    exact htarget
  change SpecializedHallLittlewoodBasisR3.coefficients h hb (integralEvaluation q)
    (FiniteSchurTransposeR6.schurTranspose h hb ht ℂ n (remainingDegree a w) hdn
      (castVector ℂ n w (stripShape a w s) (strip_card_le n a w hcard s)
        (remainingDegree a w) (allocation_degree a w ha s))) _ = _
  rw [omega_castVector h hb ht homega ℂ n w hw (stripShape a w s) hdual
    (strip_card_le n a w hcard s) (remainingDegree a w) (allocation_degree a w ha s) hdn]
  rw [FiniteSchurTransposeDegreeCastR6.coefficients_cast_of_diagram h hb n
    (allocation_degree a w ha s) (integralEvaluation q) hdn _ _ target htarget_s]
  unfold newtonCoefficient
  change (SpecializedHallLittlewoodBasisR3.basis h hb (integralEvaluation q) n _).repr _ _ = _
  congr 2

variable (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)

include hw homega hdual htarget hmon in
theorem weighted_remaining_sum (q : ℤ) (c : BudgetChoices w a → ℂ) :
    (∑ s : BudgetChoices w a, c s *
      transposeCoefficient h hb ht q n (remainingDegree a w) hdn target
        (remainingVector n a w ha hcard s)) = c (lastBudgetChoice w ha) := by
  simp_rw [remaining_coordinate n a w hw hn ha hcard h hb ht homega hdual hdn target htarget]
  exact weighted_coordinate_sum w hn ha ℂ h hb ht hmon (integralEvaluation q) hw c

include hw homega hdual hmon in
theorem weighted_remaining_sum_cast (d : ℕ) (hd : remainingDegree a w = d)
    (hdn' : d ≤ n) (target' : PartitionOf d)
    (htarget' : diagram
      (FiniteSchurMonomialSupportR6.weightedShape w (fun _ => (residual a).transpose.card)
        (fun _ => StaircaseAllocationCoordinatesR6.transposeShape (residual a) (residual_le a) hn)) =
      target'.val)
    (q : ℤ) (c : BudgetChoices w a → ℂ) :
    (∑ s : BudgetChoices w a, c s *
      transposeCoefficient h hb ht q n d hdn' target'
        (SupportedSingleAlphabetR6.castSpace n hd (remainingVector n a w ha hcard s))) =
      c (lastBudgetChoice w ha) := by
  subst d
  exact weighted_remaining_sum n a w hw hn ha hcard h hb ht homega hdual hdn'
    target' htarget' hmon q c

end Feit.StaircaseRemainingThetaCoordinatesR6
