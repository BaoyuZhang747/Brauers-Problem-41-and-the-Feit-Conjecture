import Feit.SourceUnequalRemainingThetaCoordinatesR6
import Feit.SourceUnequalNewtonCoordinateSumR6
import Feit.MixedTwoAlphabetChosenExtractionR6

/-! The literal chosen-omega coefficient on the original unequal support is
the homogeneous allocation vector of the actual remaining scalar fiber.
Its theta coordinate has the proved last-corner survivor in the larger
color, with no removal in the smaller color. Arbitrary orbit scalars are
retained until a later source character evaluation. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnequalRemainingExtractionR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6
open StaircaseYoungDiagramsR2 FiniteDualSupportAdamsR6
open SourceUnequalDualSupportR6 SourceUnequalWeightedAllocationR6
open SourceUnequalNewtonCoordinateSumR6 SourceUniformAllocationShapesR6
open FiniteHomogeneousSymmetricR3 PartitionShapeEquivalenceR3 PartitionJordanStringsR3
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3
open CenteredThetaFunctionalComparisonR6 TwoAlphabetChosenExtractionR6
open MixedStaircasePositiveAdamsProductR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀x,φ x=x^Q) (hQ : (Q:L)=0)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p)
  (lam : Lˣ) (hstable : Stable φ k lam) (a b : ℕ) (ha : 0<a) (hb : 0<b)
  [Finite (fixedTorus φ (rank k a b).factorial)]

local notation "N" => rank k a b
local notation "ξ" => dualLabel F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
local notation "O" => Support φ (Nat.factorial N) N ξ
local notation "w" => supportDegree φ (Nat.factorial N) N ξ
local notation "W" => width F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
local notation "B" => BudgetChoices F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
local notation "σ" => residuals F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
local notation "hσ" => residuals_le F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
local notation "hbudget" => budget F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
local notation "lengths" => OrdinaryUnequalLengthsR6.lengths k a b
local notation "hp" => fun i => OrdinaryUnequalLengthsR6.lengths_pos k a b (NeZero.pos k) i

def scalarWeight (c : O→ℂ) (s : B) : ℂ := ∏o,(c o)^(s.val o).card

def newtonVector (hab : b<a) (n : ℕ) (hsize : rank k a b≤n)
    (z : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha))) (hz0 : z.val=0) (s : B) :
    space ℂ n (∑t,fiberLengths lengths (shortest a ha) z t) :=
  SourceUnequalRemainingThetaCoordinatesR6.fiberVector F L p ψ φ Q hφ hQ k h2kp lam hstable
    a b ha hb hab n hsize (σ s.val) (hσ s.val) (hbudget s) z hz0

def allocationVector (hab : b<a) (n : ℕ) (hsize : rank k a b≤n)
    (z : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha))) (hz0 : z.val=0) (c : O→ℂ) :
    space ℂ n (∑t,fiberLengths lengths (shortest a ha) z t) :=
  ∑s : B,scalarWeight F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb c s •
    newtonVector F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize z hz0 s

theorem weight_bound (n : ℕ) (hsize : rank k a b≤n) (o : O) : w o*(staircase (W o)).card≤n := by
  have hs := support_value_sum F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb YoungDiagram.card rfl
  have hsum : (∑o : O,w o*((ξ).val o.val).card)=N := by
    change _=k*((staircase a).card+(staircase b).card)
    rw [Nat.mul_add]
    exact hs
  change w o*(staircase (if (ξ).val o.val=staircase a then a else b)).card≤n
  rw [← label_staircase F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb o]
  apply le_trans _ hsize
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans hsum.le

theorem budget_polynomial (n : ℕ) (hsize : rank k a b≤n) (c : O→ℂ) :
    (postOmegaLetter ℂ n n (TwoAlphabetNewtonTensorR6.formalProduct ℂ n w c
      (fun o => staircase (W o)))).coeff k =
      ∑s : B,positiveAllocationWeight
        (fun o j => (-1:ℂ)^(w o*j-1) • MvPolynomial.psum (Fin n) ℂ (w o*j))
        (fun o => MvPolynomial.C (c o)) W s.val := by
  rw [MixedTwoAlphabetChosenExtractionR6.staircase_coefficient_allocation ℂ n n w
    (supportDegree_pos φ (N).factorial N ξ) c W k
    (weight_bound F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb n hsize)]
  exact Finset.sum_subtype _ (fun s => by simp only [Finset.mem_filter,Finset.mem_univ,
    true_and,allocationDegree]) _

theorem newtonVector_val (hab : b<a) (n : ℕ) (hsize : rank k a b≤n)
    (z : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha)))
    (hz0 : z.val=0)
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput) (s : B) :
    (newtonVector F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize z hz0 s).val=
      ∏o,FiniteNewtonDeterminantR3.diagramExpression
        (fun j => (-1:ℂ)^(w o*j-1) • MvPolynomial.psum (Fin n) ℂ (w o*j))
        (StaircaseSubsetDiagramsR6.stripDiagram (W o) (s.val o)) := by
  rw [newtonVector,SourceUnequalRemainingThetaCoordinatesR6.fiberVector_val
    F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize (σ s.val) (hσ s.val)
    (hbudget s) z hz0 hdual]
  simp only [residuals,YoungDiagram.transpose_transpose]

theorem allocationVector_val (hab : b<a) (n : ℕ) (hsize : rank k a b≤n)
    (z : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha)))
    (hz0 : z.val=0)
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput) (c : O→ℂ) :
    (allocationVector F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize z hz0 c).val=
      (postOmegaLetter ℂ n n (TwoAlphabetNewtonTensorR6.formalProduct ℂ n w c
        (fun o => staircase (W o)))).coeff k := by
  rw [budget_polynomial F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb n hsize c]
  simp only [allocationVector,Submodule.coe_sum,Submodule.coe_smul]
  apply Finset.sum_congr rfl
  intro s _
  rw [newtonVector_val F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize z hz0 hdual s]
  simp only [scalarWeight,positiveAllocationWeight,Finset.prod_mul_distrib,
    ← map_pow,← map_prod,MvPolynomial.smul_eq_C_mul]
  ring

include F L p ψ φ Q hφ hQ h2kp lam hstable hb in
theorem actual_degree_le (hab : b<a) (n : ℕ) (hsize : rank k a b≤n)
    (z : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha)))
    (hz0 : z.val=0) : (∑t,fiberLengths lengths (shortest a ha) z t)≤n :=
  SourceUnequalRemainingThetaCoordinatesR6.actual_degree_le F L p ψ φ Q hφ hQ k h2kp lam hstable
    a b ha hb hab n hsize (σ ((lastBudgetChoice F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab)).val) (hσ ((lastBudgetChoice F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab)).val) (hbudget (lastBudgetChoice F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab)) z hz0

theorem newton_coordinate (hab : b<a) (n : ℕ) (hsize : rank k a b≤n)
    (z : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha)))
    (hz0 : z.val=0)
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hB : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
    (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hB ht) (q : ℤ) (s : B) :
    transposeCoefficient h hB ht q n _
      (actual_degree_le F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize z hz0)
      (CenteredFactorPartitionR6.fiberPartition lengths hp (shortest a ha) z) (newtonVector F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize z hz0 s)=
        newtonCoefficient F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n (SourceUnequalRemainingThetaCoordinatesR6.height_le k a b n hsize) ℂ h hB
          (integralEvaluation q) s :=
  SourceUnequalRemainingThetaCoordinatesR6.remaining_coordinate F L p ψ φ Q hφ hQ k h2kp lam hstable
    a b ha hb hab n hsize (σ s.val) (hσ s.val) (hbudget s) z hz0 h hB ht homega hdual q

theorem allocationVector_coordinate (hab : b<a) (n : ℕ) (hsize : rank k a b≤n)
    (z : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha)))
    (hz0 : z.val=0)
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hB : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
    (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hB ht)
    (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput) (q : ℤ) (c : O→ℂ) :
    transposeCoefficient h hB ht q n _
      (actual_degree_le F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize z hz0)
      (CenteredFactorPartitionR6.fiberPartition lengths hp (shortest a ha) z) (allocationVector F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize z hz0 c)=
        scalarWeight F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb c (lastBudgetChoice F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab) := by
  simp only [allocationVector,map_sum,map_smul,smul_eq_mul]
  simp_rw [newton_coordinate F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize z hz0
    hdual h hB ht homega q]
  exact weighted_coordinate_sum F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n (SourceUnequalRemainingThetaCoordinatesR6.height_le k a b n hsize) ℂ
    h hB ht hmon (integralEvaluation q) (scalarWeight F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb c)

end Feit.SourceUnequalRemainingExtractionR6
