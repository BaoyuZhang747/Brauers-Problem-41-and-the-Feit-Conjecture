import Feit.SourceUnequalUnitaryEtaFunctionalR6
import Feit.FiniteSignedProductTopCoefficientR6
import Feit.SourceUnequalWeightedCovectorR6

/-! The actual original two-colour GU character has eta multiplicity one
on the canonical unequal SU upper subgroup. The actual omega/top coordinate
at the full row-sum covector evaluates its theta functional. Its global GU
sign cancels the proved covector normalization sign, and the positive eta
degree cancels. The same original psi, lambda, embedding and nested labels
remain. No desired coefficient, average, total multiplicity or wavefront
identification is an assumption. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUnequalUnitaryMultiplicityR6
open FiniteDualSupportAdamsR6 FiniteTorusDualLabelsR3
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open FiniteUnitaryEigenKernelProfilesR3 StaircaseYoungDiagramsR2
open SourceUnequalUnitaryThetaFunctionalR6 SourceUnequalUnitaryEtaFunctionalR6
open OrdinaryUnequalLengthsR6 OrdinaryUnequalSelectorCoordinatesR6
open CenteredUnitaryHeisenbergR3 CenteredThetaCoefficientFunctionalR6
open CenteredThetaFunctionalComparisonR6 CenteredFactorPartitionR6
open SupportedSingleAlphabetR6 FiniteSignedProductVectorR6
open FiniteSchurOmegaFieldR6 FiniteSchurMonomialSupportR6
open PartitionShapeEquivalenceR3 SourcePacketCriterionR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hUnipotent : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hMultiplicity : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a)
  (hstable : Stable (inverseFrobenius F L) k lam)

local notation "label" => SourceUnequalActualAdamsR6.unitaryLabel F L p ψ k h2kp lam a b ha hbpos hstable
local notation "weight" => supportDegree (inverseFrobenius F L) (commonLevel (rank k a b)) (rank k a b) label
local notation "mu" => (fun o : Support (inverseFrobenius F L) (commonLevel (rank k a b)) (rank k a b) label => Subtype.val label (Subtype.val o))
local notation "signExponent" => rank k a b/2 +
  (k*FiniteGreenAlphabetR3.partitionStatistic (staircase a)+k*FiniteGreenAlphabetR3.partitionStatistic (staircase b))

include ht hs hdual homega hmon hUnipotent hMultiplicity in
theorem functional_value :
    unitaryThetaFunctional F K hquad (lengths k a b) L e hJordan
        (by rw [sum_lengths_rank k a b hab.le]; exact rank_pos ha hbpos) p h hb (rank k a b)
        (le_of_eq (sum_lengths_rank k a b hab.le))
        (castSpace (rank k a b) (sum_lengths_rank k a b hab.le).symm
          (localVector F L p ψ k h2kp lam a b ha hbpos hstable)) =
      ((eta F K hquad (lengths k a b) p).degree : ℂ) := by
  let hp := lengths_pos k a b (NeZero.pos k)
  let hmu := support_card_le_rank F L p ψ k h2kp lam a b ha hbpos hstable
  have hd : (∑ o, weight o*(mu o).card) = ∑ s, lengths k a b s :=
    (support_weighted_card F L p ψ k h2kp lam a b ha hbpos hstable).trans
      (sum_lengths_rank k a b hab.le).symm
  have hn : a≤rank k a b := by
    have hh : (staircase a).colLen 0 = a := by
      rw [← YoungDiagram.rowLen_transpose,staircase_transpose,staircase_rowLen,Nat.sub_zero]
    have hc : (staircase a).card≤k*(staircase a).card := by
      simpa only [one_mul] using Nat.mul_le_mul_right (staircase a).card
        (show 1≤k from NeZero.pos k)
    have hr : (staircase a).card≤rank k a b := by
      unfold rank
      rw [Nat.mul_add]
      omega
    exact (hh ▸ PartitionShapeEquivalenceR3.colLen_le_card (staircase a) 0).trans hr
  have htarget : diagram (weightedShape weight (fun o => (mu o).card)
      (originalShape (rank k a b) mu hmu)) = (partition (lengths k a b) hp).val := by
    exact SourceUnequalWeightedCovectorR6.weighted_covector F L p ψ (inverseFrobenius F L)
      (-(Nat.card F : ℤ)) (ActualSourceScalarLabelsR5.unitary_power F L)
      (ActualSourceScalarLabelsR5.unitary_cast_zero F L)
      k h2kp lam hstable a b ha hbpos (rank k a b) hn hab.le
      (originalShape (rank k a b) mu hmu) (originalShape_diagram (rank k a b) mu hmu)
  have hc := FiniteSignedProductTopCoefficientR6.transposeCoefficient_castVector
    h hb ht homega hdual hmon (rank k a b) weight
    (fun o => (degree_bounds _ _ _ _ o.val).1) mu hmu
    (∑ s, lengths k a b s) hd (le_of_eq (sum_lengths_rank k a b hab.le))
    (partition (lengths k a b) hp) htarget (-(Nat.card F : ℤ))
  have hv : castSpace (rank k a b) (sum_lengths_rank k a b hab.le).symm
      (localVector F L p ψ k h2kp lam a b ha hbpos hstable) =
      (-1:ℂ)^signExponent • castVector ℂ (rank k a b) weight mu hmu
        (∑ s, lengths k a b s) hd := by
    apply Subtype.ext
    simp [localVector,castVector,castSpace_val]
  rw [unitaryThetaFunctional_eq F K hquad (lengths k a b) L e hJordan
    (by rw [sum_lengths_rank k a b hab.le]; exact rank_pos ha hbpos) p h hb ht
    (rank k a b) (le_of_eq (sum_lengths_rank k a b hab.le)) hp hs hdual hUnipotent hMultiplicity,
    LinearMap.smul_apply,hv,map_smul,hc,smul_eq_mul,smul_eq_mul,mul_one]
  have hsign := SourceCovectorPartitionStatisticsR6.unequal_unitary_signs
    (R:=ℂ) k a b (NeZero.pos k) hab.le hp
  calc
    _ = ((eta F K hquad (lengths k a b) p).degree : ℂ) *
        ((-1:ℂ)^(rank k a b/2+k*FiniteGreenAlphabetR3.partitionStatistic (staircase a)+
          k*FiniteGreenAlphabetR3.partitionStatistic (staircase b)) *
          (-1:ℂ)^((∑ s, lengths k a b s)/2+
            StaircaseSchurCoefficientR3.statistic (partition (lengths k a b) hp))) := by
              rw [Nat.add_assoc]
              ring
    _ = _ := by rw [hsign,mul_one]

variable (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)

local instance : Finite (CenteredStandardSpecialUnitaryR3.standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include ht hs hdual homega hmon hUnipotent hMultiplicity in
theorem total_multiplicity_one :
    characterInnerProduct (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
      ((unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbpos) p ψ
        (SourcePacketTwoColourR6.unitaryScalarLabel F L p ψ k h2kp lam a b ha hbpos hstable)) ∘
        CenteredStandardSpecialUnitaryR3.toGU F K hquad (rank k a b) ∘
        (unitaryUpper F K hquad k a b hab).subtype) = 1 := by
  have hd : ((eta F K hquad (lengths k a b) p).degree : ℂ)≠0 :=
    Nat.cast_ne_zero.mpr (eta F K hquad (lengths k a b) p).degree_pos.ne'
  apply mul_left_cancel₀ hd
  rw [original_rho_eta_functional F K L hquad e p ψ k h2kp lam a b ha hbpos hab hstable
    h hb hs hdual hJordan hGU,
    functional_value h hb ht hs hdual homega hmon hJordan hUnipotent hMultiplicity
      F K L hquad e p ψ k h2kp lam a b ha hbpos hab hstable,mul_one]

end Feit.SourceUnequalUnitaryMultiplicityR6
