import Feit.SourceUnequalLinearEtaFunctionalR6
import Feit.FiniteSignedProductTopCoefficientR6
import Feit.SourceUnequalWeightedCovectorR6

/-! Direct actual multiplicity one for the original same-psi unequal GL
character and the canonical U1/eta used in source selection. The proof
joins the actual rho values, original theta sum, constructed functional,
proved omega and the genuine full-covector leading coefficient. Neither
the desired multiplicity nor a wavefront identification is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUnequalLinearMultiplicityOneR6
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6 SourcePacketTwoColourR6
open FiniteMatrixPrimaryOrbitsR3 SourcePacketCriterionR6 ActualSourceScalarLabelsR5
open CenteredUnipotentHeisenbergR2 OrdinaryUnequalLengthsR6
open OrdinaryUnequalSelectorCoordinatesR6 CenteredFactorPartitionR6
open SourceUnequalLinearThetaFunctionalR6 SourceUnequalLinearEtaFunctionalR6
open CenteredThetaFunctionalComparisonR6 CenteredThetaCoefficientFunctionalR6
open SupportedSingleAlphabetR6 FiniteSignedProductVectorR6
open FiniteDualSupportAdamsR6 FiniteTorusDualLabelsR3 FiniteDualSchurPolynomialsR3
open StaircaseYoungDiagramsR2 PartitionShapeEquivalenceR3

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGLunip : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hKostka : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a)
  (hstable : Stable (scalarFrobenius F L) k lam)

local notation "label" => SourceUnequalActualAdamsR6.linearLabel F L p ψ k h2kp lam a b ha hbpos hstable
local notation "weight" => supportDegree (scalarFrobenius F L) (commonLevel (rank k a b)) (rank k a b) label
local notation "mu" => (fun o : Support (scalarFrobenius F L) (commonLevel (rank k a b)) (rank k a b) label => Subtype.val label (Subtype.val o))
local notation "rho" => linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbpos) p ψ
  (linearScalarLabel F L p ψ k h2kp lam a b ha hbpos hstable)

include ht hs hdual homega hmon hGLunip hKostka in
theorem total_eta_multiplicity_one :
    characterInnerProduct (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
      ((rho : _ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a b hab).subtype) = 1 := by
  let hp : ∀ i, 0 < lengths k a b i := lengths_pos k a b (NeZero.pos k)
  let hmu : ∀ o : Support (scalarFrobenius F L) (commonLevel (rank k a b)) (rank k a b) label,
      ((label).val o.val).card ≤ rank k a b :=
    support_card_le_rank F L p ψ k h2kp lam a b ha hbpos hstable
  let hw : ∀ o, 0 < weight o := fun o => (degree_bounds _ _ _ _ o.val).1
  have hd : (∑ o, weight o * ((label).val o.val).card) = ∑ i, lengths k a b i :=
    (support_weighted_card F L p ψ k h2kp lam a b ha hbpos hstable).trans
      (sum_lengths_rank k a b hab.le).symm
  have hdn : (∑ i, lengths k a b i) ≤ rank k a b := le_of_eq (sum_lengths_rank k a b hab.le)
  have han : a ≤ rank k a b := by
    have hh : (staircase a).colLen 0 = a := by
      rw [← YoungDiagram.rowLen_transpose,staircase_transpose,staircase_rowLen,Nat.sub_zero]
    have hc : (staircase a).card ≤ rank k a b := by
      change (staircase a).card ≤ k*((staircase a).card+(staircase b).card)
      calc
        _ ≤ (staircase a).card+(staircase b).card := Nat.le_add_right _ _
        _ ≤ _ := by simpa only [one_mul] using
          Nat.mul_le_mul_right ((staircase a).card+(staircase b).card) (show 1≤k from NeZero.pos k)
    exact (hh ▸ colLen_le_card (staircase a) 0).trans hc
  have htarget : diagram (FiniteSchurMonomialSupportR6.weightedShape weight
      (fun o => ((label).val o.val).card)
      (FiniteSchurOmegaFieldR6.originalShape (rank k a b) mu hmu)) =
      (partition (lengths k a b) hp).val := by
    apply SourceUnequalWeightedCovectorR6.weighted_covector F L p ψ (scalarFrobenius F L)
      (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
      k h2kp lam hstable a b ha hbpos (rank k a b) han hab.le
    intro o
    exact FiniteSchurOmegaFieldR6.originalShape_diagram (rank k a b) mu hmu o
  have hpoly : castSpace (rank k a b) (sum_lengths_rank k a b hab.le).symm
      (localVector F L p ψ k h2kp lam a b ha hbpos hstable) =
      castVector ℂ (rank k a b) weight mu hmu
        (∑ i, lengths k a b i) hd := by
    apply Subtype.ext
    simp only [localVector,castVector,castSpace_val]
  have htop := FiniteSignedProductTopCoefficientR6.transposeCoefficient_castVector
    h hb ht homega hdual hmon (rank k a b) weight hw mu hmu
    (∑ i, lengths k a b i) hd hdn (partition (lengths k a b) hp) htarget (Nat.card F)
  have he := original_rho_eta_functional F L p ψ k h2kp lam a b ha hbpos hab hstable
    h hb hs hdual hJordan hGL
  rw [linearThetaFunctional_eq F (lengths k a b) L hJordan
    (by rw [sum_lengths_rank k a b hab.le]; exact rank_pos ha hbpos) p h hb ht (rank k a b) hdn hp hs hdual
    hGLunip hKostka,LinearMap.smul_apply,smul_eq_mul,hpoly,htop,mul_one] at he
  apply mul_left_cancel₀ (show ((eta F (lengths k a b) p).degree : ℂ)≠0 from
    Nat.cast_ne_zero.mpr (eta F (lengths k a b) p).degree_pos.ne')
  simpa only [mul_one] using he

end Feit.SourceUnequalLinearMultiplicityOneR6
