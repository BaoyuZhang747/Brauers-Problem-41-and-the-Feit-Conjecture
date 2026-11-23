import Feit.MultialphabetSparseProductR6
import Feit.CenteredThetaPolynomialProductR6
import Feit.CenteredScalarFactorNormalizationR6

/-! Literal actual scalar-fiber polynomial coordinates at the original
shifted GU matrix factor through its original centered factors.  The fixed
quadratic embedding, standard isometry and negative-q normalization remain
unchanged.  The actual theta average equals the proved polynomial average;
no ambient character or allocation-polynomial identification is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.CenteredUnitaryPolynomialCoordinatesR6
open CenteredJordanSumR2 CenteredLinearScalarCentralizerR5
open CenteredScalarFiberCoordinatesR5 WeightedZeroGradeBlocksR3
open CenteredUnitaryScalarPairR6 CenteredScalarFactorNormalizationR6.Unitary
open CenteredScalarProductCoordinatesR6.Unitary FinitePrimaryBasisIndicesR3
open FiniteScalarFrobeniusOrbitsR3 FiniteHomogeneousSymmetricR3
open FiniteUnitaryEigenKernelProfilesR3
open CenteredUnitaryScalarCentralizerR3
open PartitionShapeEquivalenceR3 SupportedSingleAlphabetR6
open CenteredThetaSchurAverageR6 CenteredThetaSchurStabilityR6
open CenteredThetaPolynomialProductR6 MultialphabetSparseProductR6

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (L : Type) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (e : K →ₐ[F] L)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hp : ∀ s, 0 < lengths s)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : normOneUnits F K hquad) (hx : x ≠ 1) (u : productNormal F K hquad lengths s₀)

abbrev dimension : ℕ := ∑ s, lengths s

include hx in
theorem fiber_degree (b : Weight (color lengths s₀)) :
    ((shiftedIndex F K hquad L e lengths s₀ hp hJordan x u.val).1.val
      (fiberOrbit F K hquad L e lengths s₀ hp x b)).val = fiberDegree lengths s₀ b := by
  simpa only [CenteredJordanSumR2.Index, Fintype.card_sigma, Fintype.card_fin] using
    pattern_at_fiber F K hquad L e lengths s₀ hp hJordan x hx u.val b

include e hp hJordan hx u in
theorem fiber_degree_le (b : Weight (color lengths s₀)) :
    fiberDegree lengths s₀ b ≤ dimension lengths := by
  rw [← fiber_degree F K hquad L e lengths s₀ hp hJordan x hx u b]
  exact Nat.le_of_lt_succ
    ((shiftedIndex F K hquad L e lengths s₀ hp hJordan x u.val).1.val
      (fiberOrbit F K hquad L e lengths s₀ hp x b)).isLt

theorem inactive_degree (o : UnitaryOrbits F L (dimension lengths))
    (ho : o ∉ Set.range (fiberOrbit F K hquad L e lengths s₀ hp x)) :
    ((shiftedIndex F K hquad L e lengths s₀ hp hJordan x u.val).1.val o).val = 0 := by
  have he := congrArg YoungDiagram.card
    (labels_off_range F K hquad L e lengths s₀ hp hJordan x u.val o ho)
  simpa only [labels, diagram_card, YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty] using he

theorem fiber_shape (b : Weight (color lengths s₀)) :
    castShape (dimension lengths) (fiber_degree F K hquad L e lengths s₀ hp hJordan x hx u b)
      ((shiftedIndex F K hquad L e lengths s₀ hp hJordan x u.val).2
        (fiberOrbit F K hquad L e lengths s₀ hp x b)) =
      (allEquiv (dimension lengths) (fiberDegree lengths s₀ b)
        (fiber_degree_le F K hquad L e lengths s₀ hp hJordan x hx u b)).symm
        (unitaryNormalPartition F K hquad (fiberLengths lengths s₀ b) L e hJordan
          (fiberDegree_pos lengths s₀ b) (normalCoordinate F K hquad lengths s₀ b u)) := by
  apply (allEquiv (dimension lengths) (fiberDegree lengths s₀ b)
    (fiber_degree_le F K hquad L e lengths s₀ hp hJordan x hx u b)).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  change diagram (castShape _ _ _) = _
  rw [castShape_diagram, unitaryNormalPartition_val]
  exact labels_at_fiber F K hquad L e lengths s₀ hp hJordan x hx u.val b

variable (P : ∀ b : Weight (color lengths s₀), space ℂ (dimension lengths) (fiberDegree lengths s₀ b))

def productVector : MultialphabetSymmetricCoordinatesR3.space ℂ (unitaryDegree F L (n := dimension lengths))
    (dimension lengths) (dimension lengths) :=
  sparseVector ℂ (unitaryDegree F L) (dimension lengths) (dimension lengths)
    (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u.val)
    (fiberOrbit F K hquad L e lengths s₀ hp x)
    (fiberDegree lengths s₀) (fiber_degree F K hquad L e lengths s₀ hp hJordan x hx u)
    (inactive_degree F K hquad L e lengths s₀ hp hJordan x u) P

theorem productVector_val :
    (productVector F K hquad L e lengths s₀ hp hJordan x hx u P).val =
      ∏ b, MvPolynomial.rename (fun k => (fiberOrbit F K hquad L e lengths s₀ hp x b,k)) (P b).val :=
  sparseVector_val ℂ (unitaryDegree F L) (dimension lengths) (dimension lengths)
    (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u.val)
    (fiberOrbit F K hquad L e lengths s₀ hp x)
    (fiberOrbit_injective F K hquad L e lengths s₀ hp x hx) (fiberDegree lengths s₀)
    (fiber_degree F K hquad L e lengths s₀ hp hJordan x hx u)
    (inactive_degree F K hquad L e lengths s₀ hp hJordan x u) P

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)

include hs in
theorem productVector_coordinate :
    (FiniteDualGreenCoordinatesR3.unitaryBasis h hb F L (dimension lengths)).repr
      (productVector F K hquad L e lengths s₀ hp hJordan x hx u P)
      (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u.val) =
      ∏ b, pointCoefficient h hb (-(Nat.card F : ℚ)) (dimension lengths) (fiberDegree lengths s₀ b)
        (fiber_degree_le F K hquad L e lengths s₀ hp hJordan x hx u b)
        (unitaryNormalPartition F K hquad (fiberLengths lengths s₀ b) L e hJordan
          (fiberDegree_pos lengths s₀ b) (normalCoordinate F K hquad lengths s₀ b u)) (P b) := by
  have hc := normalized_repr_sparse ℂ (unitaryDegree F L)
    (dimension lengths) (dimension lengths)
    (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u.val)
    (fiberOrbit F K hquad L e lengths s₀ hp x)
    (fiberOrbit_injective F K hquad L e lengths s₀ hp x hx)
    (fiberDegree lengths s₀) (fiber_degree F K hquad L e lengths s₀ hp hJordan x hx u)
    (inactive_degree F K hquad L e lengths s₀ hp hJordan x u) P h hb hs
    (fun o => (FiniteScalarFrobeniusOrbitsR3.unitaryDegree_bounds F L o).1)
    (algebraMap ℚ ℂ) (-(Nat.card F : ℚ))
    (neg_ne_zero.mpr (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F))
  change (FiniteDualGreenCoordinatesR3.unitaryBasis h hb F L (dimension lengths)).repr
    (productVector F K hquad L e lengths s₀ hp hJordan x hx u P)
    (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u.val) = _ at hc
  rw [hc]
  have hnorm := normalization_factors F K hquad L e lengths s₀ hp hJordan x hx u.val
  change algebraMap ℚ ℂ ((-(Nat.card F : ℚ)) ^
    CharacteristicBasisNormalizationR3.weightedStatistic (unitaryDegree F L)
      (MultialphabetNormalizedBaseChangeR3.labels (unitaryDegree F L) (dimension lengths)
        (dimension lengths) (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u.val))) = _ at hnorm
  rw [hnorm, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro b _
  rw [fiberOrbit_degree, pow_one, fiber_shape F K hquad L e lengths s₀ hp hJordan x hx u b]
  simp only [pointCoefficient, unitaryNormalPartition_val]
  rfl

local instance : Finite (ProductFirst F K hquad lengths s₀) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Fintype (productNormal F K hquad lengths s₀) := Fintype.ofFinite _

include hs in
theorem productVector_theta_average (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (hdn : ∀ b, fiberDegree lengths s₀ b ≤ dimension lengths) :
    (Nat.card (productNormal F K hquad lengths s₀) : ℂ)⁻¹ *
      ∑ v : productNormal F K hquad lengths s₀, (productTheta F K hquad lengths s₀ p v⁻¹ : ℂ) *
        (FiniteDualGreenCoordinatesR3.unitaryBasis h hb F L (dimension lengths)).repr
          (productVector F K hquad L e lengths s₀ hp hJordan x hx v P)
          (shiftedIndex F K hquad L e lengths s₀ hp hJordan x v.val) =
      CenteredThetaPolynomialProductR6.Unitary.polynomialAverage lengths s₀ F K hquad L e hJordan p h hb
        (dimension lengths) hdn P := by
  unfold CenteredThetaPolynomialProductR6.Unitary.polynomialAverage
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [productVector_coordinate F K hquad L e lengths s₀ hp hJordan x hx v P h hb hs]

end Feit.CenteredUnitaryPolynomialCoordinatesR6
