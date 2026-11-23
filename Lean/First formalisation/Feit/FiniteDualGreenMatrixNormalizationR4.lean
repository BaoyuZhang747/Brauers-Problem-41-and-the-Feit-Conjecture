import Feit.FiniteDualGreenMatrixValuesR4

/-! Exact normalized class-basis factors at actual matrix primary partitions.
These identities expose Q=q and Q=-q in the full-dual matrix value functions.
The unitary global positive-character sign is separate from this basis factor;
the two are combined explicitly in the final theorem. No character comparison
or scalar-to-dual parameter identification is supplied.
-/

noncomputable section
universe u v w t
namespace Feit.FiniteDualGreenMatrixNormalizationR4
open FiniteDualGreenMatrixValuesR4 FiniteDualGreenCoordinatesR3
open FiniteDualSchurPolynomialsR3 FiniteTorusDualLabelsR3
open FiniteScalarFrobeniusOrbitsR3 FinitePrimaryBasisIndicesR3
open FiniteGreenMatrixValuesR3 CharacteristicBasisNormalizationR3
open NilpotentJordanBasisInputR3 BoundedMatrixPrimaryDataR3
open CenteredStandardUnitaryGroupR3 StandardUnitaryPrimaryDataNR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I]

local instance : DecidableEq (LinearOrbits F L (Fintype.card I)) := Classical.decEq _

theorem linearValue_eq_normalized (lam : LinearLabels F L (Fintype.card I))
    (g : (Matrix I I F)ˣ) :
    FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan lam g =
      (Nat.card F : ℂ) ^ weightedStatistic (linearDegree F L) (linearData F L hJordan g) *
      (MultialphabetNormalizedBaseChangeR3.orbitBasis h hb (algebraMap ℚ ℂ)
        (linearDegree F L) (Fintype.card I) (Fintype.card I)
        (fun o => (linearDegree_bounds F L o).1) (Nat.card F)).repr
        (linearVector F L (Fintype.card I) lam) (linearIndex F L hJordan g) := by
  have he := MultialphabetNormalizedBaseChangeR3.normalizedBasis_repr h hb
    (algebraMap ℚ ℂ) (linearDegree F L) (Fintype.card I) (Fintype.card I)
    (fun o => (linearDegree_bounds F L o).1) (Nat.card F) (fieldCard_ne_zero F)
    (linearVector F L (Fintype.card I) lam) (linearIndex F L hJordan g)
  change FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan lam g =
    algebraMap ℚ ℂ ((Nat.card F : ℚ) ^ weightedStatistic (linearDegree F L)
      (labels _ _ (linearIndex F L hJordan g))) * _ at he
  simpa only [labels_linearIndex, map_pow, map_natCast] using he

end Linear

section Unitary
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u,u}) (n : ℕ)

local instance : DecidableEq (UnitaryOrbits F L n) := Classical.decEq _

theorem unitaryValue_eq_normalized (lam : UnitaryLabels F L n)
    (g : standardGU F K hquad n) :
    FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan n lam g =
      (-(Nat.card F : ℂ)) ^ weightedStatistic (unitaryDegree F L)
        (standardDataN F K L hquad e hJordan n g) *
      (MultialphabetNormalizedBaseChangeR3.orbitBasis h hb (algebraMap ℚ ℂ)
        (unitaryDegree F L) n n (fun o => (unitaryDegree_bounds F L o).1)
        (-(Nat.card F : ℚ))).repr (unitaryVector F L n lam)
        (standardIndex F K L hquad e hJordan n g) := by
  have he := MultialphabetNormalizedBaseChangeR3.normalizedBasis_repr h hb
    (algebraMap ℚ ℂ) (unitaryDegree F L) n n
    (fun o => (unitaryDegree_bounds F L o).1) (-(Nat.card F : ℚ))
    (neg_ne_zero.mpr (fieldCard_ne_zero F)) (unitaryVector F L n lam)
    (standardIndex F K L hquad e hJordan n g)
  change FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan n lam g =
    algebraMap ℚ ℂ ((-(Nat.card F : ℚ)) ^ weightedStatistic (unitaryDegree F L)
      (labels _ _ (standardIndex F K L hquad e hJordan n g))) * _ at he
  simpa only [labels_standardIndex, map_pow, map_neg, map_natCast] using he

/-- All global and basis-normalization signs are combined. The signed
Fourier powers remain inside the unsigned Schur product, exactly as in TV. -/
theorem unitaryValue_eq_all_global_signs (lam : UnitaryLabels F L n)
    (g : standardGU F K hquad n) :
    FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan n lam g =
      (-1 : ℂ) ^ (unitarySignExponent F L n lam +
        weightedStatistic (unitaryDegree F L) (standardDataN F K L hquad e hJordan n g)) *
      (Nat.card F : ℂ) ^ weightedStatistic (unitaryDegree F L)
        (standardDataN F K L hquad e hJordan n g) *
      (MultialphabetNormalizedBaseChangeR3.orbitBasis h hb (algebraMap ℚ ℂ)
        (unitaryDegree F L) n n (fun o => (unitaryDegree_bounds F L o).1)
        (-(Nat.card F : ℚ))).repr (unitaryUnsignedVector F L n lam)
        (standardIndex F K L hquad e hJordan n g) := by
  rw [unitaryValue_eq_normalized, unitaryVector_eq_signed,
    map_smul, Finsupp.smul_apply, smul_eq_mul, neg_pow, pow_add]
  ring

end Unitary
end Feit.FiniteDualGreenMatrixNormalizationR4
