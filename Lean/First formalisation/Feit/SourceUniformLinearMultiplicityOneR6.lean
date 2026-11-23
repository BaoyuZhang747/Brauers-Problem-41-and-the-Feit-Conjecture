import Feit.SourceUniformLinearEtaFunctionalR6
import Feit.FiniteSignedProductTopCoefficientR6
import Feit.SourceUniformWeightedCovectorR6

/-! Direct actual multiplicity one for the original same-psi uniform GL
character and the canonical U1/eta used in selection. The complete path is
actual rho values, the original U2 theta sum, the constructed coefficient
functional, proved omega, and the literal leading Schur Adams coefficient.
The target multiplicity is proved, never supplied as a premise. This direct
calculation does not identify a canonical-rho wavefront or invoke Taylor. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUniformLinearMultiplicityOneR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 SourcePacketCriterionR6
open CenteredUnipotentCharacterValuesR2 CenteredUnipotentHeisenbergR2
open OrdinaryUniformSelectorCoordinatesR6 CenteredFactorPartitionR6
open SourceUniformLinearThetaFunctionalR6 SourceUniformLinearEtaFunctionalR6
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
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (scalarFrobenius F L) k lam)

local notation "label" => linearDualLabel F L p ψ k hkp lam a ha hstable
local notation "weight" => supportDegree (scalarFrobenius F L) (commonLevel (rank k a)) (rank k a) label
local notation "rho" => linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
  (linearScalarLabel F L p ψ k hkp lam a ha hstable)

include ht hs hdual homega hmon hGLunip hKostka in
theorem total_eta_multiplicity_one :
    characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
      ((rho : _ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL ∘ (linearUpper F k a).subtype) = 1 := by
  let hp : ∀ i, 0 < uniformLengths k a i := fun i =>
    Nat.mul_pos (NeZero.pos k) (Nat.sub_pos_of_lt i.isLt)
  let hmu : ∀ o : Support (scalarFrobenius F L) (commonLevel (rank k a)) (rank k a) label,
      (staircase a).card ≤ rank k a := fun _ => staircase_card_le_rank k a
  let hw : ∀ o, 0 < weight o := fun o => (degree_bounds _ _ _ _ o.val).1
  have hd : (∑ o, weight o * (staircase a).card) = ∑ i, uniformLengths k a i :=
    (support_weighted_card F L p ψ k hkp lam a ha hstable).trans (sum_lengths_rank k a).symm
  have hdn : (∑ i, uniformLengths k a i) ≤ rank k a := le_of_eq (sum_lengths_rank k a)
  have han : a ≤ rank k a := by
    have hh : (staircase a).colLen 0 = a := by
      rw [← YoungDiagram.rowLen_transpose, staircase_transpose, staircase_rowLen, Nat.sub_zero]
    exact (hh ▸ PartitionShapeEquivalenceR3.colLen_le_card (staircase a) 0).trans
      (staircase_card_le_rank k a)
  have htarget : diagram (FiniteSchurMonomialSupportR6.weightedShape weight
      (fun _ => (staircase a).card)
      (FiniteSchurOmegaFieldR6.originalShape (rank k a) (fun _ => staircase a) hmu)) =
      (partition (uniformLengths k a) hp).val := by
    apply SourceUniformWeightedCovectorR6.weighted_covector weight k a (rank k a)
      (SourceUniformDualSupportR6.linear_support_degree F L p ψ k hkp lam a ha hstable)
      han _ _ (NeZero.pos k)
    intro o
    exact FiniteSchurOmegaFieldR6.originalShape_diagram (rank k a) (fun _ => staircase a) hmu o
  have hpoly : castSpace (rank k a) (sum_lengths_rank k a).symm
      (localVector F L p ψ k hkp lam a ha hstable) =
      castVector ℂ (rank k a) weight (fun _ => staircase a) hmu
        (∑ i, uniformLengths k a i) hd := by
    apply Subtype.ext
    simp only [localVector, castVector, castSpace_val]
  have htop := FiniteSignedProductTopCoefficientR6.transposeCoefficient_castVector
    h hb ht homega hdual hmon (rank k a) weight hw (fun _ => staircase a) hmu
    (∑ i, uniformLengths k a i) hd hdn (partition (uniformLengths k a) hp) htarget (Nat.card F)
  have he := original_rho_eta_functional F L p ψ k hkp lam a ha hstable h hb hs hdual hJordan hGL
  rw [linearThetaFunctional_eq F (uniformLengths k a) L hJordan
    (by rw [sum_lengths_rank]; exact rank_pos ha) p h hb ht (rank k a) hdn hp hs hdual
    hGLunip hKostka, LinearMap.smul_apply, smul_eq_mul, hpoly, htop, mul_one] at he
  apply mul_left_cancel₀ (show ((eta F (uniformLengths k a) p).degree : ℂ) ≠ 0 from
    Nat.cast_ne_zero.mpr (eta F (uniformLengths k a) p).degree_pos.ne')
  simpa only [mul_one] using he

end Feit.SourceUniformLinearMultiplicityOneR6
