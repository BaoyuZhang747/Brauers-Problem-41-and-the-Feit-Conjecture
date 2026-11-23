import Feit.CenteredScalarProductCoordinatesR6

/-! The actual shifted primary index has one degree-one scalar orbit for
each actual color fiber.  Its other labels are empty, including an absent
complementary color.  Thus its weighted partition statistic and the literal
positive/negative-q coordinate normalization factor split over the actual
centered factors.  The original quadratic embedding and standard unitary
isometry remain fixed.  No normalization or theta/eta identity is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
universe v
namespace Feit.CenteredScalarFactorNormalizationR6
open CenteredJordanSumR2 CenteredLinearScalarCentralizerR5
open CenteredScalarFiberCoordinatesR5 WeightedZeroGradeBlocksR3
open CenteredScalarBlockProfilesR6 CenteredScalarBlockExtensionR6 CenteredScalarPrimaryFactorsR6
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FinitePrimaryBasisIndicesR3 MatrixPrimaryPartitionR3
open TorusFourierSupportProjectionR6 DeterminantScalarTorusR5
open CharacteristicBasisNormalizationR3 FiniteGreenAlphabetR3

private theorem statistic_bot : partitionStatistic ⊥ = 0 := by
  unfold partitionStatistic
  apply Finset.sum_eq_zero
  intro i _
  exact False.elim (YoungDiagram.notMem_bot (i.val, 0)
    (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt))

private theorem fixedAlphabet_injective {T : Type*} [CommGroup T]
    (φ : MulAut T) (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (fixedAlphabet φ n hn) := by
  intro c d h
  have he := (scalarOrbit_eq_fixedAlphabet φ n hn 1 zero_lt_one hn c d).mp h
  exact Subtype.ext (congrArg Subtype.val he)

private theorem fiberUnits_injective {G : Type*} [Group G]
    {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
    (x : G) (hx : x ≠ 1) :
    Function.Injective (fun b : Weight (color lengths s₀) => if b.val = 1 then x else 1) := by
  intro b c he
  apply Subtype.ext
  rcases color_values lengths s₀ b with hb | hb <;>
    rcases color_values lengths s₀ c with hc | hc
  · exact hb.trans hc.symm
  · have hh : (1 : G) = x := by simpa [hb, hc] using he
    exact False.elim (hx hh.symm)
  · have hh : x = 1 := by simpa [hb, hc] using he
    exact False.elim (hx hh)
  · exact hb.trans hc.symm

theorem primaryPartition_off_fiberScalars (K : Type) [Field K]
    {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
    (L : Type v) [Field L] (e : K →+* L)
    (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v,v})
    (x : Kˣ) (u : CenteredScalarCentralizerPairR6.ProductFirst K lengths s₀)
    (a : L) (ha : ∀ b, a ≠ e (fiberScalar K lengths s₀ x b)) :
    primaryPartition hJordan
      (((CenteredLinearScalarElementR5.scalarHom K lengths s₀ x *
        (CenteredScalarCentralizerPairR6.blockHom K lengths s₀ u).val).val).map e) a = ⊥ := by
  apply (MatrixPrimarySupportR3.diagram_card_eq_zero _).mp
  rw [primaryPartition_card, shifted_block_profile_embedding]
  apply Finset.sum_eq_zero
  intro b _
  exact if_neg (ha b)

namespace Linear
open CenteredLinearScalarElementR5 CenteredScalarCentralizerPairR6

variable (F : Type) [Field F] [Finite F] (L : Type v) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hn : 1 ≤ Fintype.card (CenteredJordanSumR2.Index lengths))

def fiberOrbit (x : Fˣ) (b : Weight (color lengths s₀)) :
    LinearOrbits F L (Fintype.card (CenteredJordanSumR2.Index lengths)) :=
  fixedAlphabet (scalarFrobenius F L) _ hn
    (linearUnitsEquiv F L (if b.val = 1 then x else 1))

omit [IsAlgClosed L] in
theorem fiberOrbit_injective (x : Fˣ) (hx : x ≠ 1) :
    Function.Injective (fiberOrbit F L lengths s₀ hn x) :=
  (fixedAlphabet_injective _ _ hn).comp
    ((linearUnitsEquiv F L).injective.comp (fiberUnits_injective lengths s₀ x hx))

omit [IsAlgClosed L] in
theorem fiberOrbit_degree (x : Fˣ) (b : Weight (color lengths s₀)) :
    linearDegree F L (fiberOrbit F L lengths s₀ hn x b) = 1 :=
  degree_fixedAlphabet _ _ hn _

variable (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v,v})

theorem labels_off_range (x : Fˣ) (u : ProductFirst F lengths s₀)
    (o : LinearOrbits F L (Fintype.card (CenteredJordanSumR2.Index lengths)))
    (ho : o ∉ Set.range (fiberOrbit F L lengths s₀ hn x)) :
    labels _ _ (CenteredScalarProductCoordinatesR6.Linear.shiftedIndex
      F L lengths s₀ hJordan x u) o = ⊥ := by
  let a : Lˣ := Quotient.out o.val
  have hq : Quotient.mk _ a = o.val := Quotient.out_eq o.val
  rw [CenteredScalarProductCoordinatesR6.Linear.shiftedIndex, labels_linearIndex]
  change linearOrbitPartition F L hJordan (scalarHom F lengths s₀ x *
    (blockHom F lengths s₀ u).val) o.val = ⊥
  rw [← hq, linearOrbitPartition_mk]
  apply primaryPartition_off_fiberScalars F lengths s₀ L (algebraMap F L) hJordan x u a
  intro b he
  apply ho
  refine ⟨b, Subtype.ext ?_⟩
  change Quotient.mk _ (Units.map (algebraMap F L).toMonoidHom
    (if b.val = 1 then x else 1)) = o.val
  have hu : Units.map (algebraMap F L).toMonoidHom (if b.val = 1 then x else 1) = a := by
    apply Units.ext
    by_cases hb : b.val = 1 <;> simpa [fiberScalar, hb] using he.symm
  exact (congrArg (Quotient.mk _) hu).trans hq

theorem pattern_at_fiber (x : Fˣ) (hx : x ≠ 1) (u : ProductFirst F lengths s₀)
    (b : Weight (color lengths s₀)) :
    (((CenteredScalarProductCoordinatesR6.Linear.shiftedIndex F L lengths s₀ hJordan x u).1.val
      (fiberOrbit F L lengths s₀ hn x b)).val) =
      Fintype.card (CenteredJordanSumR2.Index (fiberLengths lengths s₀ b)) := by
  have he := CenteredScalarProductCoordinatesR6.Linear.label_card_at_fiber
    F L lengths s₀ hJordan hn x hx u b
  simpa only [labels, PartitionShapeEquivalenceR3.diagram_card, fiberOrbit] using he

include hn in
theorem weightedStatistic_factors (x : Fˣ) (hx : x ≠ 1) (u : ProductFirst F lengths s₀) :
    weightedStatistic (linearDegree F L)
      (labels _ _ (CenteredScalarProductCoordinatesR6.Linear.shiftedIndex
        F L lengths s₀ hJordan x u)) =
      ∑ b : Weight (color lengths s₀),
        partitionStatistic (primaryPartition hJordan ((u b).val.val.map (algebraMap F L)) 1) := by
  unfold weightedStatistic
  symm
  apply Fintype.sum_of_injective (fiberOrbit F L lengths s₀ hn x)
    (fiberOrbit_injective F L lengths s₀ hn x hx)
  · intro o ho
    rw [labels_off_range F L lengths s₀ hn hJordan x u o ho, statistic_bot, mul_zero]
  · intro b
    rw [fiberOrbit_degree, one_mul]
    exact congrArg partitionStatistic
      (CenteredScalarProductCoordinatesR6.Linear.labels_at_fiber
        F L lengths s₀ hJordan hn x hx u b).symm

include hn in
theorem normalization_factors (x : Fˣ) (hx : x ≠ 1) (u : ProductFirst F lengths s₀) :
    algebraMap ℚ ℂ ((Nat.card F : ℚ) ^ weightedStatistic (linearDegree F L)
      (labels _ _ (CenteredScalarProductCoordinatesR6.Linear.shiftedIndex
        F L lengths s₀ hJordan x u))) =
      ∏ b : Weight (color lengths s₀), algebraMap ℚ ℂ ((Nat.card F : ℚ) ^
        partitionStatistic (primaryPartition hJordan ((u b).val.val.map (algebraMap F L)) 1)) := by
  rw [weightedStatistic_factors F L lengths s₀ hn hJordan x hx u,
    ← Finset.prod_pow_eq_pow_sum, map_prod]

end Linear

namespace Unitary
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryScalarPairR6
open CenteredUnitaryScalarGreenSupportR6 CenteredStandardUnitaryGroupR3
open FiniteUnitaryEigenKernelProfilesR3 FiniteGreenMatrixValuesR3
open StandardUnitaryPrimaryDataNR3 StandardUnitaryPrimaryDataR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (L : Type v) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (e : K →ₐ[F] L)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hp : ∀ s, 0 < lengths s)

def fiberOrbit (x : normOneUnits F K hquad) (b : Weight (color lengths s₀)) :
    UnitaryOrbits F L (∑ s, lengths s) :=
  fixedAlphabet (inverseFrobenius F L) _
    (CenteredUnitaryTwoAlphabetExpressionR6.dimension_pos lengths s₀ hp)
    (unitaryUnitsEquiv F L K hquad e (if b.val = 1 then x else 1))

omit [IsAlgClosed L] in
theorem fiberOrbit_injective (x : normOneUnits F K hquad) (hx : x ≠ 1) :
    Function.Injective (fiberOrbit F K hquad L e lengths s₀ hp x) :=
  (fixedAlphabet_injective _ _ _).comp
    ((unitaryUnitsEquiv F L K hquad e).injective.comp (fiberUnits_injective lengths s₀ x hx))

omit [IsAlgClosed L] in
theorem fiberOrbit_degree (x : normOneUnits F K hquad) (b : Weight (color lengths s₀)) :
    unitaryDegree F L (fiberOrbit F K hquad L e lengths s₀ hp x b) = 1 :=
  degree_fixedAlphabet _ _
    (CenteredUnitaryTwoAlphabetExpressionR6.dimension_pos lengths s₀ hp) _

variable (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v,v})

theorem labels_off_range (x : normOneUnits F K hquad) (u : ProductFirst F K hquad lengths s₀)
    (o : UnitaryOrbits F L (∑ s, lengths s))
    (ho : o ∉ Set.range (fiberOrbit F K hquad L e lengths s₀ hp x)) :
    labels _ _ (CenteredScalarProductCoordinatesR6.Unitary.shiftedIndex
      F K hquad L e lengths s₀ hp hJordan x u) o = ⊥ := by
  let a : Lˣ := Quotient.out o.val
  have hq : Quotient.mk _ a = o.val := Quotient.out_eq o.val
  rw [CenteredScalarProductCoordinatesR6.Unitary.shiftedIndex, labels_standardIndex,
    standardDataN_value F K L hquad e hJordan _ _ o a hq,
    primaryPartition_standardUnitaryEquiv, shifted_val_linear]
  apply primaryPartition_off_fiberScalars K lengths s₀ L e.toRingHom hJordan x.val
    (forgetProduct F K hquad lengths s₀ u) a
  intro b he
  apply ho
  refine ⟨b, Subtype.ext ?_⟩
  change Quotient.mk _ (Units.map e.toRingHom.toMonoidHom
    (if b.val = 1 then x else 1).val) = o.val
  have hu : Units.map e.toRingHom.toMonoidHom (if b.val = 1 then x else 1).val = a := by
    apply Units.ext
    by_cases hb : b.val = 1 <;> simpa [fiberScalar, hb] using he.symm
  exact (congrArg (Quotient.mk _) hu).trans hq

theorem pattern_at_fiber (x : normOneUnits F K hquad) (hx : x ≠ 1)
    (u : ProductFirst F K hquad lengths s₀) (b : Weight (color lengths s₀)) :
    (((CenteredScalarProductCoordinatesR6.Unitary.shiftedIndex
      F K hquad L e lengths s₀ hp hJordan x u).1.val
      (fiberOrbit F K hquad L e lengths s₀ hp x b)).val) =
      Fintype.card (CenteredJordanSumR2.Index (fiberLengths lengths s₀ b)) := by
  have he := CenteredScalarProductCoordinatesR6.Unitary.label_card_at_fiber
    F K hquad L e lengths s₀ hp hJordan x hx u b
  simpa only [labels, PartitionShapeEquivalenceR3.diagram_card, fiberOrbit] using he

theorem weightedStatistic_factors (x : normOneUnits F K hquad) (hx : x ≠ 1)
    (u : ProductFirst F K hquad lengths s₀) :
    weightedStatistic (unitaryDegree F L)
      (labels _ _ (CenteredScalarProductCoordinatesR6.Unitary.shiftedIndex
        F K hquad L e lengths s₀ hp hJordan x u)) =
      ∑ b : Weight (color lengths s₀),
        partitionStatistic (primaryPartition hJordan ((u b).val.val.map e) 1) := by
  unfold weightedStatistic
  symm
  apply Fintype.sum_of_injective (fiberOrbit F K hquad L e lengths s₀ hp x)
    (fiberOrbit_injective F K hquad L e lengths s₀ hp x hx)
  · intro o ho
    rw [labels_off_range F K hquad L e lengths s₀ hp hJordan x u o ho, statistic_bot, mul_zero]
  · intro b
    rw [fiberOrbit_degree, one_mul]
    exact congrArg partitionStatistic
      (CenteredScalarProductCoordinatesR6.Unitary.labels_at_fiber
        F K hquad L e lengths s₀ hp hJordan x hx u b).symm

theorem normalization_factors (x : normOneUnits F K hquad) (hx : x ≠ 1)
    (u : ProductFirst F K hquad lengths s₀) :
    algebraMap ℚ ℂ ((-(Nat.card F : ℚ)) ^ weightedStatistic (unitaryDegree F L)
      (labels _ _ (CenteredScalarProductCoordinatesR6.Unitary.shiftedIndex
        F K hquad L e lengths s₀ hp hJordan x u))) =
      ∏ b : Weight (color lengths s₀), algebraMap ℚ ℂ ((-(Nat.card F : ℚ)) ^
        partitionStatistic (primaryPartition hJordan ((u b).val.val.map e) 1)) := by
  rw [weightedStatistic_factors F K hquad L e lengths s₀ hp hJordan x hx u,
    ← Finset.prod_pow_eq_pow_sum, map_prod]

end Unitary
end Feit.CenteredScalarFactorNormalizationR6
