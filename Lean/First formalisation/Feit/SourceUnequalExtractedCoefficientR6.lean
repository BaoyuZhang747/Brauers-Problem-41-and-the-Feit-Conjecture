import Feit.SourceUnequalRemainingExtractionR6
import Feit.TwoAlphabetRemainingVectorR6

/-! The actual original-support coefficient vector for the unequal source
is the remaining allocation vector. Its genuine theta coordinate is the
product of orbit scalars only in the original larger staircase label.
Every shape rewrite and the survivor scalar are derived. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnequalExtractedCoefficientR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6
open StaircaseYoungDiagramsR2 FiniteDualSupportAdamsR6
open SourceUnequalDualSupportR6 SourceUnequalNewtonCoordinateSumR6
open SourceUnequalRemainingExtractionR6 SourceUniformAllocationShapesR6
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3
open TwoAlphabetNewtonTensorR6 TwoAlphabetRemainingVectorR6 TwoAlphabetChosenExtractionR6
open CenteredThetaFunctionalComparisonR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀x,φ x=x^Q) (hQ : (Q:L)=0)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p)
  (lam : Lˣ) (hstable : Stable φ k lam) (a b : ℕ) (ha : 0<a) (hb : 0<b)
  [Finite (fixedTorus φ (rank k a b).factorial)]
  (hab : b<a) (n : ℕ) (hsize : rank k a b≤n)
  (z : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha)))
  (hz0 : z.val=0)

local notation "N" => rank k a b
local notation "ξ" => dualLabel F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
local notation "O" => Support φ (Nat.factorial N) N ξ
local notation "w" => supportDegree φ (Nat.factorial N) N ξ
local notation "W" => width F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
local notation "ll" => OrdinaryUnequalLengthsR6.lengths k a b
local notation "hp" => OrdinaryUnequalLengthsR6.lengths_pos k a b (NeZero.pos k)
local notation "dd" => ∑t,fiberLengths ll (shortest a ha) z t
local notation "last" => lastBudgetChoice F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab

theorem coefficientVector_eq_allocation (c : O→ℂ)
    (hP : @MvPolynomial.IsWeightedHomogeneous ℂ ℕ
      (@CommRing.toCommSemiring ℂ Complex.commRing) (Bool × Fin n) _
      (fun i => i.2.val+1) (formalProduct ℂ n w c (fun o => (ξ).val o.val)) n)
    (hd : k+dd=n) (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput) :
    coefficientVector ℂ n n n k dd (formalProduct ℂ n w c (fun o => (ξ).val o.val)) hP hd =
      allocationVector F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize z hz0 c := by
  apply Subtype.ext
  rw [coefficientVector_val,
    allocationVector_val F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize z hz0 hdual c]
  exact congrArg (fun mu => (postOmegaLetter ℂ n n (formalProduct ℂ n w c mu)).coeff k)
    (funext (SourceUnequalWeightedAllocationR6.label_staircase
      F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb))

theorem last_scalarWeight (c : O→ℂ) :
    scalarWeight F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb c last =
      ∏o,c o ^ (if (ξ).val o.val=staircase a then 1 else 0) := by
  simp only [scalarWeight,lastBudgetChoice,lastChoice]
  apply Finset.prod_congr rfl
  intro o _
  by_cases ho : (ξ).val o.val=staircase a
  · simp only [dif_pos ho,if_pos ho,Finset.card_singleton]
  · simp only [dif_neg ho,if_neg ho,Finset.card_empty]

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hB : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hB ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)

include homega hmon in
theorem coefficientVector_coordinate (c : O→ℂ)
    (hP : @MvPolynomial.IsWeightedHomogeneous ℂ ℕ
      (@CommRing.toCommSemiring ℂ Complex.commRing) (Bool × Fin n) _
      (fun i => i.2.val+1) (formalProduct ℂ n w c (fun o => (ξ).val o.val)) n)
    (hd : k+dd=n) (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput) (q : ℤ) :
    transposeCoefficient h hB ht q n dd
      (actual_degree_le F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n hsize z hz0)
      (CenteredFactorPartitionR6.fiberPartition ll hp (shortest a ha) z)
      (coefficientVector ℂ n n n k dd (formalProduct ℂ n w c (fun o => (ξ).val o.val)) hP hd) =
        ∏o,c o ^ (if (ξ).val o.val=staircase a then 1 else 0) := by
  rw [coefficientVector_eq_allocation F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n
    hsize z hz0 c hP hd hdual,
    allocationVector_coordinate F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab n
      hsize z hz0 hdual h hB ht homega hmon q c]
  exact last_scalarWeight F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab c

end Feit.SourceUnequalExtractedCoefficientR6
