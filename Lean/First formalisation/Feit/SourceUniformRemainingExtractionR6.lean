import Feit.SourceUniformRemainingCoordinatesR6
import Feit.TwoAlphabetChosenExtractionR6

/-! After the chosen alphabet has undergone its proved omega/one-row
extraction, its literal coefficient polynomial is the actual homogeneous
remaining-fiber allocation vector. Applying the remaining transpose
coordinate gives the product of the original orbit scalars. The polynomial
identity and both degree/target matches are proved; no raw oneAlphabet
functional equality is used. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUniformRemainingExtractionR6
open StaircaseYoungDiagramsR2 StaircaseAdamsProductR6 StaircaseAllocationCoordinateSumR6
open SourceUniformRemainingCoordinatesR6 SourceUniformAllocationShapesR6
open CenteredUnipotentCharacterValuesR2 CenteredScalarFiberCoordinatesR5
open CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3
open FiniteHomogeneousSymmetricR3 OrdinaryUniformTorusLabelR6
open CenteredThetaFunctionalComparisonR6 TwoAlphabetChosenExtractionR6
open StaircasePositiveAdamsProductR6

variable {O : Type*} [Fintype O] [DecidableEq O]
  (w : O → ℕ) (k a n : ℕ) (hk : 0 < k) (ha : 2 ≤ a)
  (hw : (∑ o, w o) = k) (hsize : rank k a ≤ n)
  (b : Weight (color (uniformLengths k a) (shortest a (by omega)))) (hb0 : b.val = 0)

def scalarWeight (c : O → ℂ) (s : BudgetChoices w a) : ℂ :=
  ∏ o, (c o)^(s.val o).card

def allocationVector (c : O → ℂ) :
    space ℂ n (∑ t, fiberLengths (uniformLengths k a) (shortest a (by omega)) b t) :=
  ∑ s : BudgetChoices w a, scalarWeight w a c s • fiberVector w k a n hk ha hw hsize b hb0 s

include hw hsize in
theorem weight_bound (o : O) : w o * (staircase a).card ≤ n := by
  have hle : w o ≤ k := by
    rw [← hw]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  exact (Nat.mul_le_mul_right (staircase a).card hle).trans hsize

include hw hsize in
theorem budget_polynomial (hwpos : ∀ o, 0 < w o) (c : O → ℂ) :
    (postOmegaLetter ℂ n n (TwoAlphabetNewtonTensorR6.formalProduct ℂ n w c
      (fun _ => staircase a))).coeff k =
      ∑ s : BudgetChoices w a, positiveAllocationWeight
        (fun o j => (-1 : ℂ)^(w o*j-1) • MvPolynomial.psum (Fin n) ℂ (w o*j))
        (fun o => MvPolynomial.C (c o)) s.val := by
  rw [staircase_coefficient_allocation ℂ n n w hwpos c a k (weight_bound w k a n hw hsize)]
  exact Finset.sum_subtype _ (fun s => by simp only [Finset.mem_filter, Finset.mem_univ,
    true_and, hw]) _

variable (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)

include hdual in
theorem allocationVector_val (hwpos : ∀ o, 0 < w o) (c : O → ℂ) :
    (allocationVector w k a n hk ha hw hsize b hb0 c).val =
      (postOmegaLetter ℂ n n (TwoAlphabetNewtonTensorR6.formalProduct ℂ n w c
        (fun _ => staircase a))).coeff k := by
  rw [budget_polynomial w k a n hw hsize hwpos c]
  simp only [allocationVector, Submodule.coe_sum, Submodule.coe_smul]
  apply Finset.sum_congr rfl
  intro s _
  rw [fiberVector_val w k a n hk ha hw hsize b hb0 hdual hwpos s]
  simp only [scalarWeight, positiveAllocationWeight, Finset.prod_mul_distrib,
    ← map_pow, ← map_prod, MvPolynomial.smul_eq_C_mul]
  ring

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)

include homega hdual hmon in
theorem allocationVector_coordinate (hwpos : ∀ o, 0 < w o) (q : ℤ) (c : O → ℂ) :
    transposeCoefficient h hb ht q n _ (actual_degree_le w k a n hk ha hw hsize b hb0)
      (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
        (fun s => Nat.mul_pos hk (Nat.sub_pos_of_lt s.isLt)) (shortest a (by omega)) b)
      (allocationVector w k a n hk ha hw hsize b hb0 c) = ∏ o, c o := by
  simp only [allocationVector, map_sum, map_smul, smul_eq_mul]
  rw [weighted_fiber_sum w k a n hk ha hw hsize b hb0 h hb ht homega hdual hmon hwpos q]
  simp only [scalarWeight, lastBudgetChoice, Finset.card_singleton, pow_one]

end Feit.SourceUniformRemainingExtractionR6
