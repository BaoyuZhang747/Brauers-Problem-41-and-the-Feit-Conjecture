import Feit.FullDualUnipotentCoordinateR6
import Feit.CenteredThetaFunctionalComparisonR6

/-! The full-dual GU formula at a genuine unipotent matrix and its actual
centered U2 theta average. Singleton primary support is proved from the
actual filtered inclusion, retaining the same standard Hermitian isometry
and embedding e. The auxiliary polynomial projection equality is literal;
the uniform consumer discharges it with the proved identity-alphabet
projection. No average value, functional comparison or multiplicity-one
assertion is an input here. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.FullDualUnitaryThetaAverageR6
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3
open MultialphabetSupportProjectionR6 SupportedSingleAlphabetR6
open FiniteScalarFrobeniusOrbitsR3 FiniteTorusDualLabelsR3
open FiniteUnitaryEigenKernelProfilesR3 CenteredStandardUnitaryGroupR3
open FiniteDualSchurPolynomialsR3 FiniteGreenMatrixValuesR3
open TorusFourierSupportProjectionR6 UnipotentGreenSingleAlphabetR6
open UnipotentGreenSchurValuesR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

section Values
variable (n : ℕ) (hn : 0 < n) (lam : UnitaryLabels F L n)
  (P : FiniteHomogeneousSymmetricR3.space ℂ n n)

local instance : DecidableEq (UnitaryOrbits F L n) := Classical.decEq _

include hs in
theorem unitaryValue_of_projection
    (hproj : keepVariables ℂ n {fixedAlphabet (inverseFrobenius F L) n hn 1}
      (unitaryVector F L n lam).val =
      MvPolynomial.rename (fun j => (fixedAlphabet (inverseFrobenius F L) n hn 1,j)) P.val)
    (g : standardGU F K hquad n) (hu : IsNilpotent (g.val.val - 1)) :
    FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan n lam g =
      algebraMap ℚ ℂ ((-(Nat.card F : ℚ)) ^ FiniteGreenAlphabetR3.partitionStatistic
        (unitaryPartition F K hquad L e hJordan n hn g hu).val) *
      SpecializedHallLittlewoodBasisR3.coefficients h hb
        ((algebraMap ℚ ℂ).comp
          (SpecializedHallLittlewoodBasisR3.parameterEvaluation (-(Nat.card F : ℚ))⁻¹)) P
        ((allEquiv n n le_rfl).symm (unitaryPartition F K hquad L e hJordan n hn g hu)) :=
  FullDualUnipotentCoordinateR6.normalized_coordinate h hb hs (unitaryDegree F L) n
    (fun o => (unitaryDegree_bounds F L o).1) (-(Nat.card F : ℚ))
    (neg_ne_zero.mpr (fieldCard_ne_zero F))
    (fixedAlphabet (inverseFrobenius F L) n hn 1)
    (degree_fixedAlphabet (inverseFrobenius F L) n hn 1)
    (unitaryVector F L n lam) P hproj
    (FiniteGreenMatrixValuesR3.standardIndex F K L hquad e hJordan n g)
    (standardIndex_supported F K hquad L e hJordan n hn g hu)

end Values

section Average
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3
open CenteredThetaCoefficientFunctionalR6 CenteredThetaSchurAverageR6
variable {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (hn : 0 < ∑ s, lengths s)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (lam : UnitaryLabels F L (∑ s, lengths s))
  (P : FiniteHomogeneousSymmetricR3.space ℂ (∑ s, lengths s) (∑ s, lengths s))

local instance : Fintype (normal F K hquad lengths) := Fintype.ofFinite _

include hs in
theorem theta_average_of_projection
    (hproj : keepVariables ℂ (∑ s, lengths s)
      {fixedAlphabet (inverseFrobenius F L) (∑ s, lengths s) hn 1}
      (unitaryVector F L (∑ s, lengths s) lam).val =
      MvPolynomial.rename (fun j =>
        (fixedAlphabet (inverseFrobenius F L) (∑ s, lengths s) hn 1,j)) P.val) :
    (Nat.card (normal F K hquad lengths) : ℂ)⁻¹ *
      ∑ u : normal F K hquad lengths, (theta F K hquad lengths p u⁻¹ : ℂ) *
        FullGreenFormulaCharactersR4.unitaryCharacter h hb hJordan hGU F K L hquad e
          (∑ s, lengths s) hn lam
          (StandardUnitaryInductionR3.inclusion F K hquad lengths (∑ s, lengths s) rfl u.val) =
      unitaryThetaFunctional F K hquad lengths L e hJordan hn p h hb
        (∑ s, lengths s) le_rfl P := by
  rw [unitaryThetaFunctional, coefficientFunctional_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [FullGreenFormulaCharactersR4.unitaryCharacter_apply,
    unitaryValue_of_projection h hb hs F K L hquad e hJordan
      (∑ s, lengths s) hn lam P hproj _
      (StandardInductionUnipotentR6.unitary_inclusion F K hquad lengths
        (∑ s, lengths s) rfl u.val)]
  simp only [unitaryNormalPartition, mul_assoc]

end Average

section ReindexedAverage
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3
open CenteredThetaCoefficientFunctionalR6
variable {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (n : ℕ) (hsize : ∑ s, lengths s = n) (hn : 0 < n)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (lam : UnitaryLabels F L n)
  (P : FiniteHomogeneousSymmetricR3.space ℂ n n)

local instance : Fintype (normal F K hquad lengths) := Fintype.ofFinite _

include hs in
theorem theta_average_of_projection_rank
    (hproj : keepVariables ℂ n {fixedAlphabet (inverseFrobenius F L) n hn 1}
      (unitaryVector F L n lam).val =
      MvPolynomial.rename (fun j => (fixedAlphabet (inverseFrobenius F L) n hn 1,j)) P.val) :
    (Nat.card (normal F K hquad lengths) : ℂ)⁻¹ *
      ∑ u : normal F K hquad lengths, (theta F K hquad lengths p u⁻¹ : ℂ) *
        FullGreenFormulaCharactersR4.unitaryCharacter h hb hJordan hGU F K L hquad e
          n hn lam (StandardUnitaryInductionR3.inclusion F K hquad lengths n hsize u.val) =
      unitaryThetaFunctional F K hquad lengths L e hJordan (by omega) p h hb
        n (le_of_eq hsize) (castSpace n hsize.symm P) := by
  subst n
  exact theta_average_of_projection h hb hs F K L hquad e hJordan lengths hn p hGU lam P hproj

end ReindexedAverage
end Feit.FullDualUnitaryThetaAverageR6
