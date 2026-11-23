import Feit.SourceUniformUnitaryThetaFunctionalR6
import Feit.FiniteSignedProductTopCoefficientR6
import Feit.SourceUniformWeightedCovectorR6

/-! The actual original uniform GU character has total eta multiplicity one
on the literal canonical SU upper subgroup. The genuine theta functional is
evaluated by the proved omega and leading-coordinate identities at the
actual centered covector partition. Its global GU sign cancels the actual
theta normalization sign, and the positive Heisenberg degree is cancelled.
No target character value, coefficient, functional equality or multiplicity
is a hypothesis. This does not identify the true rho wavefront partition. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUniformUnitaryMultiplicityR6
open FiniteDualSupportAdamsR6 FiniteTorusDualLabelsR3
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open FiniteUnitaryEigenKernelProfilesR3 StaircaseYoungDiagramsR2
open SourceUniformDualSupportR6 SourceUniformUnitaryThetaFunctionalR6
open CenteredUnipotentCharacterValuesR2 OrdinaryUniformSelectorCoordinatesR6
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
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (inverseFrobenius F L) k lam)

local notation "label" => unitaryDualLabel F L p ψ k hkp lam a ha hstable
local notation "weight" => supportDegree (inverseFrobenius F L) (commonLevel (rank k a)) (rank k a) label

include ht hs hdual homega hmon hUnipotent hMultiplicity in
theorem functional_value :
    unitaryThetaFunctional F K hquad (uniformLengths k a) L e hJordan
        (by rw [sum_lengths_rank]; exact rank_pos ha) p h hb (rank k a)
        (le_of_eq (sum_lengths_rank k a))
        (castSpace (rank k a) (sum_lengths_rank k a).symm
          (localVector F L p ψ k hkp lam a ha hstable)) =
      ((eta F K hquad (uniformLengths k a) p).degree : ℂ) := by
  let hp : ∀ s, 0 < uniformLengths k a s :=
    fun s => Nat.mul_pos (NeZero.pos k) (Nat.sub_pos_of_lt s.isLt)
  let hmu : ∀ _ : Support (inverseFrobenius F L) (commonLevel (rank k a)) (rank k a) label,
      (staircase a).card ≤ rank k a := fun _ => staircase_card_le_rank k a
  have hd : (∑ o, weight o * (staircase a).card) = ∑ s, uniformLengths k a s :=
    (support_weighted_card F L p ψ k hkp lam a ha hstable).trans (sum_lengths_rank k a).symm
  have hn : a ≤ rank k a := by
    have hh : (staircase a).colLen 0 = a := by
      rw [← YoungDiagram.rowLen_transpose, staircase_transpose, staircase_rowLen, Nat.sub_zero]
    exact (hh ▸ PartitionShapeEquivalenceR3.colLen_le_card (staircase a) 0).trans
      (staircase_card_le_rank k a)
  have htarget : diagram (weightedShape weight (fun _ => (staircase a).card)
      (originalShape (rank k a) (fun _ => staircase a) hmu)) =
        (partition (uniformLengths k a) hp).val := by
    change _ = shape (uniformLengths k a)
    rw [SourceCovectorPartitionStatisticsR6.uniform_shape k a (NeZero.pos k)]
    apply SourceUniformWeightedCovectorR6.weighted_diagram weight k a (rank k a)
      (unitary_support_degree F L p ψ k hkp lam a ha hstable) hn
    intro o
    exact originalShape_diagram (rank k a) (fun _ => staircase a) hmu o
  have hc := FiniteSignedProductTopCoefficientR6.transposeCoefficient_castVector
    h hb ht homega hdual hmon (rank k a) weight
    (fun o => (FiniteTorusDualLabelsR3.degree_bounds _ _ _ _ o.val).1)
    (fun _ => staircase a) hmu (∑ s, uniformLengths k a s) hd
    (le_of_eq (sum_lengths_rank k a)) (partition (uniformLengths k a) hp) htarget
    (-(Nat.card F : ℤ))
  have hv : castSpace (rank k a) (sum_lengths_rank k a).symm
      (localVector F L p ψ k hkp lam a ha hstable) =
      (-1 : ℂ)^((rank k a)/2 + k * FiniteGreenAlphabetR3.partitionStatistic (staircase a)) •
        castVector ℂ (rank k a) weight (fun _ => staircase a) hmu
          (∑ s, uniformLengths k a s) hd := by
    apply Subtype.ext
    simp [localVector, castVector, castSpace_val]
  rw [unitaryThetaFunctional_eq F K hquad (uniformLengths k a) L e hJordan
    (by rw [sum_lengths_rank]; exact rank_pos ha) p h hb ht (rank k a)
    (le_of_eq (sum_lengths_rank k a)) hp hs hdual hUnipotent hMultiplicity,
    LinearMap.smul_apply, hv, map_smul, hc, smul_eq_mul, smul_eq_mul, mul_one]
  have hsign := SourceCovectorPartitionStatisticsR6.uniform_unitary_signs
    (R := ℂ) k a (NeZero.pos k) hp
  calc
    _ = ((eta F K hquad (uniformLengths k a) p).degree : ℂ) *
        ((-1 : ℂ)^((rank k a)/2 + k * FiniteGreenAlphabetR3.partitionStatistic (staircase a)) *
          (-1 : ℂ)^((∑ s, uniformLengths k a s)/2 +
            StaircaseSchurCoefficientR3.statistic (partition (uniformLengths k a) hp))) := by ring
    _ = _ := by rw [hsign, mul_one]

variable (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)

local instance : Finite (CenteredStandardSpecialUnitaryR3.standardSU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include ht hs hdual homega hmon hUnipotent hMultiplicity in
theorem total_multiplicity_one :
    characterInnerProduct (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
      ((unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
        (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) ∘
        CenteredStandardSpecialUnitaryR3.toGU F K hquad (rank k a) ∘
        (unitaryUpper F K hquad k a).subtype) = 1 := by
  have hd : ((eta F K hquad (uniformLengths k a) p).degree : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (eta F K hquad (uniformLengths k a) p).degree_pos.ne'
  apply mul_left_cancel₀ hd
  rw [← original_rho_canonical_eta_coefficient F L p ψ k hkp lam a ha hstable
    K hquad e h hb hs hdual hJordan hGU,
    functional_value h hb ht hs hdual homega hmon hJordan hUnipotent hMultiplicity
      F K L hquad e p ψ k hkp lam a ha hstable, mul_one]

end Feit.SourceUniformUnitaryMultiplicityR6
