import Feit.MultialphabetProductCoordinatesR6
import Feit.CenteredScalarPrimaryFactorsR6
import Feit.CenteredScalarTwoAlphabetExpressionR6
import Feit.CenteredUnitaryTwoAlphabetExpressionR6

/-! Product coordinates at the actual original shifted GL/GU matrix index.
The two surviving labels are proved to be the primary partitions of the
actual centered factors. All local alphabets still have the global number
of variables: no change-of-variable-count stability, Green-value product
decomposition, or theta-functional evaluation is asserted here. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe v
namespace Feit.CenteredScalarProductCoordinatesR6
open CenteredJordanSumR2 CenteredLinearScalarCentralizerR5
open CenteredScalarFiberCoordinatesR5 WeightedZeroGradeBlocksR3
open FiniteScalarFrobeniusOrbitsR3 FiniteDualGreenCoordinatesR3
open FinitePrimaryBasisIndicesR3 MultialphabetSymmetricProductR3
open TorusFourierSupportProjectionR6 DeterminantScalarTorusR5
open MatrixPrimaryPartitionR3 FiniteMatrixPrimaryOrbitsR3

theorem factor_primary_card (K : Type) [Field K]
    {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
    (L : Type v) [Field L] (e : K →+* L)
    (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v,v})
    (u : CenteredScalarCentralizerPairR6.ProductFirst K lengths s₀)
    (b : Weight (color lengths s₀)) :
    (primaryPartition hJordan ((u b).val.val.map e) 1).card =
      Fintype.card (CenteredJordanSumR2.Index (fiberLengths lengths s₀ b)) := by
  have hn : IsNilpotent ((u b).val.val - 1) :=
    WeightedMatrixFiltrationR2.isNilpotent_of_positive_filtration _ 1 (by decide) _
      (u b).property
  have hm : IsNilpotent ((u b).val.val.map e - 1) := by
    simpa only [map_sub, map_one, RingHom.mapMatrix_apply] using hn.map e.mapMatrix
  rw [UnipotentPrimaryPartitionR3.primaryPartition_one _ _ hm,
    NilpotentPartitionR3.partition_card]
  exact Module.finrank_fintype_fun_eq_card L

namespace Linear
open CenteredLinearScalarElementR5 CenteredScalarCentralizerPairR6

variable (F : Type) [Field F] [Finite F] (L : Type v) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v,v})

abbrev shiftedIndex (x : Fˣ) (u : ProductFirst F lengths s₀) :=
  linearIndex F L hJordan (scalarHom F lengths s₀ x * (blockHom F lengths s₀ u).val)

theorem labels_at_fiber (hn : 1 ≤ Fintype.card (CenteredJordanSumR2.Index lengths))
    (x : Fˣ) (hx : x ≠ 1) (u : ProductFirst F lengths s₀)
    (b : Weight (color lengths s₀)) :
    labels _ _ (shiftedIndex F L lengths s₀ hJordan x u)
      (fixedAlphabet (scalarFrobenius F L) (Fintype.card (CenteredJordanSumR2.Index lengths)) hn
        (linearUnitsEquiv F L (if b.val = 1 then x else 1))) =
      primaryPartition hJordan ((u b).val.val.map (algebraMap F L)) 1 := by
  rw [shiftedIndex, labels_linearIndex]
  change linearOrbitPartition F L hJordan
    (scalarHom F lengths s₀ x * (blockHom F lengths s₀ u).val)
      (Quotient.mk _ (Units.map (algebraMap F L).toMonoidHom
        (if b.val = 1 then x else 1))) = _
  rw [linearOrbitPartition_mk]
  have he := CenteredScalarPrimaryFactorsR6.primaryPartition_at_fiber
    F lengths s₀ L (algebraMap F L) hJordan x hx u b
  by_cases hb : b.val = 1 <;>
    simpa [CenteredScalarBlockProfilesR6.fiberScalar, hb] using he

theorem label_card_at_fiber (hn : 1 ≤ Fintype.card (CenteredJordanSumR2.Index lengths))
    (x : Fˣ) (hx : x ≠ 1) (u : ProductFirst F lengths s₀)
    (b : Weight (color lengths s₀)) :
    (labels _ _ (shiftedIndex F L lengths s₀ hJordan x u)
      (fixedAlphabet (scalarFrobenius F L) (Fintype.card (CenteredJordanSumR2.Index lengths)) hn
        (linearUnitsEquiv F L (if b.val = 1 then x else 1)))).card =
      Fintype.card (CenteredJordanSumR2.Index (fiberLengths lengths s₀ b)) := by
  rw [labels_at_fiber F L lengths s₀ hJordan hn x hx u b]
  exact factor_primary_card F lengths s₀ L (algebraMap F L) hJordan u b

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

theorem product_coordinate (x : Fˣ) (u : ProductFirst F lengths s₀)
    (p : ∀ o, FiniteHomogeneousSymmetricR3.space ℂ (Fintype.card (CenteredJordanSumR2.Index lengths))
      (((shiftedIndex F L lengths s₀ hJordan x u).1.val o).val)) :
    (linearBasis h hb F L (Fintype.card (CenteredJordanSumR2.Index lengths))).repr
      (vector ℂ (linearDegree F L) (Fintype.card (CenteredJordanSumR2.Index lengths))
        (Fintype.card (CenteredJordanSumR2.Index lengths)) (shiftedIndex F L lengths s₀ hJordan x u).1 p)
      (shiftedIndex F L lengths s₀ hJordan x u) =
        algebraMap ℚ ℂ ((Nat.card F : ℚ) ^
          CharacteristicBasisNormalizationR3.weightedStatistic (linearDegree F L)
            (labels _ _ (shiftedIndex F L lengths s₀ hJordan x u))) *
        ∏ o, (SpecializedHallLittlewoodBasisR3.basis h hb
          ((algebraMap ℚ ℂ).comp (SpecializedHallLittlewoodBasisR3.parameterEvaluation
            ((Nat.card F : ℚ) ^ linearDegree F L o)⁻¹))
          (Fintype.card (CenteredJordanSumR2.Index lengths)) _).repr (p o)
            ((shiftedIndex F L lengths s₀ hJordan x u).2 o) := by
  exact MultialphabetProductCoordinatesR6.normalized_repr_product h hb ℂ
    (linearDegree F L) (Fintype.card (CenteredJordanSumR2.Index lengths)) (Fintype.card (CenteredJordanSumR2.Index lengths))
    (fun o => (linearDegree_bounds F L o).1) (algebraMap ℚ ℂ)
    (Nat.card F) (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F)
    (shiftedIndex F L lengths s₀ hJordan x u).1 p
    (shiftedIndex F L lengths s₀ hJordan x u).2

theorem product_coordinate_off (x : Fˣ) (u : ProductFirst F lengths s₀)
    (k : MultialphabetExponentCoordinatesR3.Patterns
      (linearDegree F L (n := Fintype.card (CenteredJordanSumR2.Index lengths))) (Fintype.card (CenteredJordanSumR2.Index lengths)))
    (p : ∀ o, FiniteHomogeneousSymmetricR3.space ℂ (Fintype.card (CenteredJordanSumR2.Index lengths)) (k.val o).val)
    (hk : (shiftedIndex F L lengths s₀ hJordan x u).1 ≠ k) :
    (linearBasis h hb F L (Fintype.card (CenteredJordanSumR2.Index lengths))).repr
      (vector ℂ (linearDegree F L) (Fintype.card (CenteredJordanSumR2.Index lengths))
        (Fintype.card (CenteredJordanSumR2.Index lengths)) k p)
      (shiftedIndex F L lengths s₀ hJordan x u) = 0 := by
  exact MultialphabetProductCoordinatesR6.normalized_repr_product_off h hb ℂ
    (linearDegree F L) (Fintype.card (CenteredJordanSumR2.Index lengths)) (Fintype.card (CenteredJordanSumR2.Index lengths))
    (fun o => (linearDegree_bounds F L o).1) (algebraMap ℚ ℂ)
    (Nat.card F) (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F) k p _ hk

end Linear

namespace Unitary
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryScalarPairR6
open CenteredUnitaryScalarGreenSupportR6 CenteredStandardUnitaryGroupR3
open FiniteGreenMatrixValuesR3 StandardUnitaryPrimaryDataNR3 StandardUnitaryPrimaryDataR3
open FiniteUnitaryEigenKernelProfilesR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (L : Type v) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (e : K →ₐ[F] L)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hp : ∀ s, 0 < lengths s)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v,v})

abbrev shiftedIndex (x : normOneUnits F K hquad) (u : ProductFirst F K hquad lengths s₀) :=
  standardIndex F K L hquad e hJordan (∑ s, lengths s)
    (standardUnitaryEquiv F K hquad lengths (shifted F K hquad lengths s₀ hp x u))

theorem labels_at_fiber (x : normOneUnits F K hquad) (hx : x ≠ 1)
    (u : ProductFirst F K hquad lengths s₀) (b : Weight (color lengths s₀)) :
    labels _ _ (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u)
      (fixedAlphabet (inverseFrobenius F L) (∑ s, lengths s)
        (CenteredUnitaryTwoAlphabetExpressionR6.dimension_pos lengths s₀ hp)
        (unitaryUnitsEquiv F L K hquad e (if b.val = 1 then x else 1))) =
      primaryPartition hJordan ((u b).val.val.map e) 1 := by
  rw [shiftedIndex, labels_standardIndex]
  rw [standardDataN_value F K L hquad e hJordan _ _ _
    (Units.map e.toRingHom.toMonoidHom (if b.val = 1 then x else 1).val) rfl,
    primaryPartition_standardUnitaryEquiv, shifted_val_linear]
  have hxv : x.val ≠ 1 := fun he => hx (Subtype.ext he)
  have he := CenteredScalarPrimaryFactorsR6.primaryPartition_at_fiber
    K lengths s₀ L e.toRingHom hJordan x.val hxv
    (forgetProduct F K hquad lengths s₀ u) b
  by_cases hb : b.val = 1 <;>
    simpa [CenteredScalarBlockProfilesR6.fiberScalar, hb, forgetProduct] using he

theorem label_card_at_fiber (x : normOneUnits F K hquad) (hx : x ≠ 1)
    (u : ProductFirst F K hquad lengths s₀) (b : Weight (color lengths s₀)) :
    (labels _ _ (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u)
      (fixedAlphabet (inverseFrobenius F L) (∑ s, lengths s)
        (CenteredUnitaryTwoAlphabetExpressionR6.dimension_pos lengths s₀ hp)
        (unitaryUnitsEquiv F L K hquad e (if b.val = 1 then x else 1)))).card =
      Fintype.card (CenteredJordanSumR2.Index (fiberLengths lengths s₀ b)) := by
  rw [labels_at_fiber F K hquad L e lengths s₀ hp hJordan x hx u b]
  exact factor_primary_card K lengths s₀ L e.toRingHom hJordan
    (forgetProduct F K hquad lengths s₀ u) b

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

theorem product_coordinate (x : normOneUnits F K hquad) (u : ProductFirst F K hquad lengths s₀)
    (p : ∀ o, FiniteHomogeneousSymmetricR3.space ℂ (∑ s, lengths s)
      (((shiftedIndex F K hquad L e lengths s₀ hp hJordan x u).1.val o).val)) :
    (unitaryBasis h hb F L (∑ s, lengths s)).repr
      (vector ℂ (unitaryDegree F L) (∑ s, lengths s) (∑ s, lengths s)
        (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u).1 p)
      (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u) =
        algebraMap ℚ ℂ ((-(Nat.card F : ℚ)) ^
          CharacteristicBasisNormalizationR3.weightedStatistic (unitaryDegree F L)
            (labels _ _ (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u))) *
        ∏ o, (SpecializedHallLittlewoodBasisR3.basis h hb
          ((algebraMap ℚ ℂ).comp (SpecializedHallLittlewoodBasisR3.parameterEvaluation
            ((-(Nat.card F : ℚ)) ^ unitaryDegree F L o)⁻¹))
          (∑ s, lengths s) _).repr (p o)
            ((shiftedIndex F K hquad L e lengths s₀ hp hJordan x u).2 o) := by
  exact MultialphabetProductCoordinatesR6.normalized_repr_product h hb ℂ
    (unitaryDegree F L) (∑ s, lengths s) (∑ s, lengths s)
    (fun o => (unitaryDegree_bounds F L o).1) (algebraMap ℚ ℂ)
    (-(Nat.card F : ℚ)) (neg_ne_zero.mpr (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F))
    (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u).1 p
    (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u).2

theorem product_coordinate_off (x : normOneUnits F K hquad)
    (u : ProductFirst F K hquad lengths s₀)
    (k : MultialphabetExponentCoordinatesR3.Patterns
      (unitaryDegree F L (n := ∑ s, lengths s)) (∑ s, lengths s))
    (p : ∀ o, FiniteHomogeneousSymmetricR3.space ℂ (∑ s, lengths s) (k.val o).val)
    (hk : (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u).1 ≠ k) :
    (unitaryBasis h hb F L (∑ s, lengths s)).repr
      (vector ℂ (unitaryDegree F L) (∑ s, lengths s) (∑ s, lengths s) k p)
      (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u) = 0 := by
  exact MultialphabetProductCoordinatesR6.normalized_repr_product_off h hb ℂ
    (unitaryDegree F L) (∑ s, lengths s) (∑ s, lengths s)
    (fun o => (unitaryDegree_bounds F L o).1) (algebraMap ℚ ℂ)
    (-(Nat.card F : ℚ)) (neg_ne_zero.mpr (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F)) k p _ hk

end Unitary
end Feit.CenteredScalarProductCoordinatesR6
