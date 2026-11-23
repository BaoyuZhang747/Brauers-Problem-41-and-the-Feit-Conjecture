import Feit.SourceUnequalAllocationCoordinatesR6
import Feit.FiniteSchurOmegaFieldR6
import Feit.FiniteSchurTransposeDegreeCastR6

/-! The actual remaining-fiber theta coordinate of a contained allocation
on the original unequal same-psi support. Both the degree and the covector
are derived from the original centered strings. The constructed signed
Newton vector is sent by omega to the literal Schur product whose coordinate
was computed by the allocation theorem. No functional or target equality
is supplied as a premise. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnequalRemainingThetaCoordinatesR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6
open StaircaseYoungDiagramsR2 FiniteDualSupportAdamsR6
open SourceUnequalDualSupportR6 SourceUnequalWeightedAllocationR6
open SourceUnequalAllocationCoordinatesR6 SourceUnequalAllocationShapesR6
open SourceUniformAllocationShapesR6 WeightedStaircaseAllocationR6
open FiniteHomogeneousSymmetricR3 PartitionShapeEquivalenceR3 PartitionJordanStringsR3
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3
open CenteredThetaFunctionalComparisonR6 FiniteSchurOmegaFieldR6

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
local notation "lengths" => OrdinaryUnequalLengthsR6.lengths k a b
local notation "hp" => fun i => OrdinaryUnequalLengthsR6.lengths_pos k a b (NeZero.pos k) i

theorem height_le (n : ℕ) (hsize : N≤n) : a≤n := by
  have hh : (staircase a).colLen 0=a := by
    rw [← YoungDiagram.rowLen_transpose,staircase_transpose,staircase_rowLen,Nat.sub_zero]
  apply (hh ▸ colLen_le_card (staircase a) 0).trans
  apply le_trans (Nat.le_add_right (staircase a).card (staircase b).card)
  apply le_trans _ hsize
  change (staircase a).card+(staircase b).card≤k*((staircase a).card+(staircase b).card)
  simpa only [one_mul] using Nat.mul_le_mul_right
    ((staircase a).card+(staircase b).card) (show 1≤k from NeZero.pos k)

theorem actual_target (hab : b<a) (n : ℕ) (hsize : N≤n)
    (σ : O→YoungDiagram) (hσ : ∀o,σ o≤(ξ).val o.val)
    (hbudget : (∑o,w o*removed ((ξ).val o.val) (σ o))=k)
    (z : Weight (color lengths (shortest a ha))) (hz0 : z.val=0) :
    diagram (targetShape F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n (height_le k a b n hsize) σ hσ hbudget)=
      ((CenteredFactorPartitionR6.fiberPartition lengths hp (shortest a ha) z)).val := by
  rw [targetShape_diagram]
  exact (SourceUnequalAllocationShapesR6.remaining_partition k a b (NeZero.pos k) ha z hz0).symm

theorem actual_degree (hab : b<a) (n : ℕ) (hsize : N≤n)
    (σ : O→YoungDiagram) (hσ : ∀o,σ o≤(ξ).val o.val)
    (hbudget : (∑o,w o*removed ((ξ).val o.val) (σ o))=k)
    (z : Weight (color lengths (shortest a ha))) (hz0 : z.val=0) : (∑o,w o*(σ o).transpose.card)=(∑t,fiberLengths lengths (shortest a ha) z t) :=
  (diagram_card (targetShape F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n (height_le k a b n hsize) σ hσ hbudget)).symm.trans
    ((congrArg YoungDiagram.card
      (actual_target F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize σ hσ hbudget z hz0)).trans
        ((CenteredFactorPartitionR6.fiberPartition lengths hp (shortest a ha) z)).property)

theorem residual_card_le (n : ℕ) (hsize : N≤n)
    (σ : O→YoungDiagram) (hσ : ∀o,σ o≤(ξ).val o.val) (o : O) : (σ o).transpose.card≤n := by
  rw [card_transpose]
  exact (Finset.card_le_card (hσ o)).trans
    ((label_card_le φ (N).factorial ℂ N ξ o.val).trans hsize)

theorem degree_le (n : ℕ) (hsize : N≤n)
    (σ : O→YoungDiagram) (hσ : ∀o,σ o≤(ξ).val o.val) : (∑o,w o*(σ o).transpose.card)≤n := by
  apply le_trans _ hsize
  have hs := support_value_sum F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb YoungDiagram.card rfl
  have hsum : (∑o : O,w o*((ξ).val o.val).card)=N := by
    change _=k*((staircase a).card+(staircase b).card)
    rw [Nat.mul_add]
    exact hs
  apply le_trans _ hsum.le
  apply Finset.sum_le_sum
  intro o _
  rw [card_transpose]
  exact Nat.mul_le_mul_left (w o) (Finset.card_le_card (hσ o))

theorem actual_degree_le (hab : b<a) (n : ℕ) (hsize : N≤n)
    (σ : O→YoungDiagram) (hσ : ∀o,σ o≤(ξ).val o.val)
    (hbudget : (∑o,w o*removed ((ξ).val o.val) (σ o))=k)
    (z : Weight (color lengths (shortest a ha))) (hz0 : z.val=0) : (∑t,fiberLengths lengths (shortest a ha) z t)≤n := by
  rw [← actual_degree F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize σ hσ hbudget z hz0]
  exact degree_le F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb n hsize σ hσ

def fiberVector (hab : b<a) (n : ℕ) (hsize : N≤n)
    (σ : O→YoungDiagram) (hσ : ∀o,σ o≤(ξ).val o.val)
    (hbudget : (∑o,w o*removed ((ξ).val o.val) (σ o))=k)
    (z : Weight (color lengths (shortest a ha))) (hz0 : z.val=0) : space ℂ n (∑t,fiberLengths lengths (shortest a ha) z t) :=
  FiniteSignedProductVectorR6.castVector ℂ n w (fun o => (σ o).transpose)
    (residual_card_le F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb n hsize σ hσ) (∑t,fiberLengths lengths (shortest a ha) z t)
    (actual_degree F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize σ hσ hbudget z hz0)

theorem fiberVector_val (hab : b<a) (n : ℕ) (hsize : N≤n)
    (σ : O→YoungDiagram) (hσ : ∀o,σ o≤(ξ).val o.val)
    (hbudget : (∑o,w o*removed ((ξ).val o.val) (σ o))=k)
    (z : Weight (color lengths (shortest a ha))) (hz0 : z.val=0)
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput) :
    (fiberVector F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize σ hσ hbudget z hz0).val=
      ∏o,FiniteNewtonDeterminantR3.diagramExpression
        (fun j => (-1:ℂ)^(w o*j-1) • MvPolynomial.psum (Fin n) ℂ (w o*j)) (σ o).transpose := by
  exact FiniteSignedProductVectorR6.castVector_val ℂ n w (fun o => (σ o).transpose)
    (residual_card_le F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb n hsize σ hσ) (∑t,fiberLengths lengths (shortest a ha) z t)
    (actual_degree F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize σ hσ hbudget z hz0)
    hdual (supportDegree_pos φ (N).factorial N ξ)

theorem remaining_coordinate (hab : b<a) (n : ℕ) (hsize : N≤n)
    (σ : O→YoungDiagram) (hσ : ∀o,σ o≤(ξ).val o.val)
    (hbudget : (∑o,w o*removed ((ξ).val o.val) (σ o))=k)
    (z : Weight (color lengths (shortest a ha))) (hz0 : z.val=0)
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hB : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
    (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hB ht)
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput) (q : ℤ) :
    transposeCoefficient h hB ht q n (∑t,fiberLengths lengths (shortest a ha) z t)
      (actual_degree_le F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize σ hσ hbudget z hz0)
      (CenteredFactorPartitionR6.fiberPartition lengths hp (shortest a ha) z) (fiberVector F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize σ hσ hbudget z hz0)=
        coefficient F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n (height_le k a b n hsize) σ hσ hbudget
          ℂ h hB (integralEvaluation q) := by
  change SpecializedHallLittlewoodBasisR3.coefficients h hB (integralEvaluation q)
    (FiniteSchurTransposeR6.schurTranspose h hB ht ℂ n (∑t,fiberLengths lengths (shortest a ha) z t) _
      (FiniteSignedProductVectorR6.castVector ℂ n w (fun o => (σ o).transpose) _ (∑t,fiberLengths lengths (shortest a ha) z t) _)) _ = _
  rw [omega_castVector h hB ht homega ℂ n w (supportDegree_pos φ (N).factorial N ξ)
    (fun o => (σ o).transpose) hdual
    (residual_card_le F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb n hsize σ hσ) (∑t,fiberLengths lengths (shortest a ha) z t)
    (actual_degree F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize σ hσ hbudget z hz0)
    (actual_degree_le F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize σ hσ hbudget z hz0)]
  rw [FiniteSchurTransposeDegreeCastR6.coefficients_cast_of_diagram h hB n
    (actual_degree F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize σ hσ hbudget z hz0)
    (integralEvaluation q)
    (actual_degree_le F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize σ hσ hbudget z hz0)
    _ _ (CenteredFactorPartitionR6.fiberPartition lengths hp (shortest a ha) z)
    (actual_target F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize σ hσ hbudget z hz0)]
  unfold coefficient
  change (SpecializedHallLittlewoodBasisR3.basis h hB (integralEvaluation q) n _).repr _ _ = _
  congr 2

end Feit.SourceUnequalRemainingThetaCoordinatesR6
