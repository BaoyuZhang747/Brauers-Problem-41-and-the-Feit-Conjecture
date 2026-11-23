import Feit.CenteredThetaSchurAverageR6
import Feit.HallLittlewoodSchurStabilityR6
import Feit.MatrixPrimaryReindexR3

/-! The local theta labels are literally the primary partitions of the
original centered factor matrices, before standard-coordinate transport.
The same local Schur--HL value can be extracted over the complex numbers in
any larger alphabet. Only the registered universal zero-adjoining input is
used for variable-count stability; the actual coefficient map is explicit. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CenteredThetaSchurStabilityR6
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3
open SingleAlphabetGreenNormalizationR6 CenteredThetaSchurAverageR6
open UnipotentGreenSchurValuesR6 MatrixPrimaryPartitionR3 MatrixPrimaryReindexR3

section Coefficients
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

def complexSchurHLValue (Q : ℚ) (n d : ℕ) (hdn : d ≤ n)
    (lam mu : PartitionOf d) : ℂ :=
  algebraMap ℚ ℂ (Q ^ FiniteGreenAlphabetR3.partitionStatistic mu.val) *
    SpecializedHallLittlewoodBasisR3.coefficients h hb
      ((algebraMap ℚ ℂ).comp (SpecializedHallLittlewoodBasisR3.parameterEvaluation Q⁻¹))
      (FiniteSchurHomogeneityR3.schurVector ℂ n d ((allEquiv n d hdn).symm lam))
      ((allEquiv n d hdn).symm mu)

theorem complexSchurHLValue_eq
    (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
    (Q : ℚ) (n d : ℕ) (hdn : d ≤ n) (lam mu : PartitionOf d) :
    complexSchurHLValue h hb Q n d hdn lam mu = (schurHLValue h hb Q d lam mu : ℂ) := by
  rw [complexSchurHLValue,
    HallLittlewoodSchurStabilityR6.specialized_schur_coordinates h hb hs
      ((algebraMap ℚ ℂ).comp (SpecializedHallLittlewoodBasisR3.parameterEvaluation Q⁻¹))
      d n d hdn le_rfl lam mu]
  change _ = algebraMap ℚ ℂ (schurHLValue h hb Q d lam mu)
  simp only [schurHLValue, map_mul, SpecializedHallLittlewoodBasisR3.schur_coefficients,
    RingHom.comp_apply, partitionEquiv]

end Coefficients

section Linear
open CenteredUnipotentHeisenbergR2
variable (F : Type) [Field F] [Finite F]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hn : 0 < ∑ s, lengths s)

theorem linearNormalPartition_val (u : normal F lengths) :
    (linearNormalPartition F lengths L hJordan hn u).val =
      primaryPartition hJordan (u.val.val.val.map (algebraMap F L)) 1 := by
  rw [linearNormalPartition, linearPartitionN_val]
  change primaryPartition hJordan
    (Matrix.reindex (StandardLinearInductionR3.indexEquiv lengths (∑ s, lengths s) rfl)
      (StandardLinearInductionR3.indexEquiv lengths (∑ s, lengths s) rfl)
      (u.val.val.val.map (algebraMap F L))) 1 = _
  exact primaryPartition_reindex _ _ _ _

end Linear

section Unitary
open CenteredUnitaryThetaRadicalR3 CenteredStandardUnitaryGroupR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hn : 0 < ∑ s, lengths s)

theorem unitaryNormalPartition_val (u : normal F K hquad lengths) :
    (unitaryNormalPartition F K hquad lengths L e hJordan hn u).val =
      primaryPartition hJordan (u.val.val.val.map e) 1 := by
  rw [unitaryNormalPartition, unitaryPartition_val]
  change primaryPartition hJordan
    ((standardUnitaryEquiv F K hquad lengths
      (UnitaryStaircaseInductionR3.guInclusion F K hquad lengths u.val)).val.val.map e) 1 = _
  exact StandardUnitaryPrimaryDataR3.primaryPartition_standardUnitaryEquiv
    F K L hquad e hJordan lengths _ 1

end Unitary
end Feit.CenteredThetaSchurStabilityR6
