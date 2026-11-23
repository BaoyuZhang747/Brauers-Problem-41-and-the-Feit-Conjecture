import Feit.MultialphabetSparseProductR6
import Feit.CenteredThetaPolynomialProductR6
import Feit.CenteredScalarFactorNormalizationR6

/-! The literal product of arbitrary actual scalar-fiber polynomials has,
at the original shifted GL matrix, the product of normalized original
factor coordinates.  The theta average is therefore the actual polynomial
product average already compared with the eta/transpose coordinates.  The
support, degree transports, primary labels and normalization are proved.
No ambient character or allocation-polynomial identification is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.CenteredLinearPolynomialCoordinatesR6
open CenteredJordanSumR2 CenteredLinearScalarCentralizerR5
open CenteredScalarFiberCoordinatesR5 WeightedZeroGradeBlocksR3
open CenteredScalarCentralizerPairR6 CenteredScalarFactorNormalizationR6.Linear
open CenteredScalarProductCoordinatesR6.Linear FinitePrimaryBasisIndicesR3
open FiniteScalarFrobeniusOrbitsR3 FiniteHomogeneousSymmetricR3
open PartitionShapeEquivalenceR3 SupportedSingleAlphabetR6
open CenteredThetaSchurAverageR6 CenteredThetaSchurStabilityR6
open CenteredThetaPolynomialProductR6 MultialphabetSparseProductR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hn : 1 ≤ Fintype.card (CenteredJordanSumR2.Index lengths))
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : Fˣ) (hx : x ≠ 1) (u : productNormal F lengths s₀)

abbrev dimension : ℕ := Fintype.card (CenteredJordanSumR2.Index lengths)

include hx in
theorem fiber_degree (b : Weight (color lengths s₀)) :
    ((shiftedIndex F L lengths s₀ hJordan x u.val).1.val
      (fiberOrbit F L lengths s₀ hn x b)).val = fiberDegree lengths s₀ b := by
  simpa only [CenteredJordanSumR2.Index, Fintype.card_sigma, Fintype.card_fin] using
    pattern_at_fiber F L lengths s₀ hn hJordan x hx u.val b

include L hn hJordan hx u in
theorem fiber_degree_le (b : Weight (color lengths s₀)) :
    fiberDegree lengths s₀ b ≤ dimension lengths := by
  rw [← fiber_degree F L lengths s₀ hn hJordan x hx u b]
  exact Nat.le_of_lt_succ
    ((shiftedIndex F L lengths s₀ hJordan x u.val).1.val
      (fiberOrbit F L lengths s₀ hn x b)).isLt

theorem inactive_degree (o : LinearOrbits F L (dimension lengths))
    (ho : o ∉ Set.range (fiberOrbit F L lengths s₀ hn x)) :
    ((shiftedIndex F L lengths s₀ hJordan x u.val).1.val o).val = 0 := by
  have he := congrArg YoungDiagram.card
    (labels_off_range F L lengths s₀ hn hJordan x u.val o ho)
  simpa only [labels, diagram_card, YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty] using he

theorem fiber_shape (b : Weight (color lengths s₀)) :
    castShape (dimension lengths) (fiber_degree F L lengths s₀ hn hJordan x hx u b)
      ((shiftedIndex F L lengths s₀ hJordan x u.val).2 (fiberOrbit F L lengths s₀ hn x b)) =
      (allEquiv (dimension lengths) (fiberDegree lengths s₀ b)
        (fiber_degree_le F L lengths s₀ hn hJordan x hx u b)).symm
        (linearNormalPartition F (fiberLengths lengths s₀ b) L hJordan
          (fiberDegree_pos lengths s₀ b) (normalCoordinate F lengths s₀ b u)) := by
  apply (allEquiv (dimension lengths) (fiberDegree lengths s₀ b)
    (fiber_degree_le F L lengths s₀ hn hJordan x hx u b)).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  change diagram (castShape _ _ _) = _
  rw [castShape_diagram, linearNormalPartition_val]
  exact labels_at_fiber F L lengths s₀ hJordan hn x hx u.val b

variable (P : ∀ b : Weight (color lengths s₀), space ℂ (dimension lengths) (fiberDegree lengths s₀ b))

def productVector : MultialphabetSymmetricCoordinatesR3.space ℂ (linearDegree F L (n := dimension lengths))
    (dimension lengths) (dimension lengths) :=
  sparseVector ℂ (linearDegree F L) (dimension lengths) (dimension lengths)
    (shiftedIndex F L lengths s₀ hJordan x u.val) (fiberOrbit F L lengths s₀ hn x)
    (fiberDegree lengths s₀) (fiber_degree F L lengths s₀ hn hJordan x hx u)
    (inactive_degree F L lengths s₀ hn hJordan x u) P

theorem productVector_val :
    (productVector F L lengths s₀ hn hJordan x hx u P).val =
      ∏ b, MvPolynomial.rename (fun k => (fiberOrbit F L lengths s₀ hn x b,k)) (P b).val :=
  sparseVector_val ℂ (linearDegree F L) (dimension lengths) (dimension lengths)
    (shiftedIndex F L lengths s₀ hJordan x u.val) (fiberOrbit F L lengths s₀ hn x)
    (fiberOrbit_injective F L lengths s₀ hn x hx) (fiberDegree lengths s₀)
    (fiber_degree F L lengths s₀ hn hJordan x hx u)
    (inactive_degree F L lengths s₀ hn hJordan x u) P

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)

include hs in
theorem productVector_coordinate :
    (FiniteDualGreenCoordinatesR3.linearBasis h hb F L (dimension lengths)).repr
      (productVector F L lengths s₀ hn hJordan x hx u P)
      (shiftedIndex F L lengths s₀ hJordan x u.val) =
      ∏ b, pointCoefficient h hb (Nat.card F) (dimension lengths) (fiberDegree lengths s₀ b)
        (fiber_degree_le F L lengths s₀ hn hJordan x hx u b)
        (linearNormalPartition F (fiberLengths lengths s₀ b) L hJordan
          (fiberDegree_pos lengths s₀ b) (normalCoordinate F lengths s₀ b u)) (P b) := by
  have hc := normalized_repr_sparse ℂ (linearDegree F L)
    (dimension lengths) (dimension lengths) (shiftedIndex F L lengths s₀ hJordan x u.val)
    (fiberOrbit F L lengths s₀ hn x) (fiberOrbit_injective F L lengths s₀ hn x hx)
    (fiberDegree lengths s₀) (fiber_degree F L lengths s₀ hn hJordan x hx u)
    (inactive_degree F L lengths s₀ hn hJordan x u) P h hb hs
    (fun o => (FiniteScalarFrobeniusOrbitsR3.linearDegree_bounds F L o).1)
    (algebraMap ℚ ℂ) (Nat.card F) (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F)
  change (FiniteDualGreenCoordinatesR3.linearBasis h hb F L (dimension lengths)).repr
    (productVector F L lengths s₀ hn hJordan x hx u P)
    (shiftedIndex F L lengths s₀ hJordan x u.val) = _ at hc
  rw [hc]
  have hnorm := normalization_factors F L lengths s₀ hn hJordan x hx u.val
  change algebraMap ℚ ℂ ((Nat.card F : ℚ) ^
    CharacteristicBasisNormalizationR3.weightedStatistic (linearDegree F L)
      (MultialphabetNormalizedBaseChangeR3.labels (linearDegree F L) (dimension lengths)
        (dimension lengths) (shiftedIndex F L lengths s₀ hJordan x u.val))) = _ at hnorm
  rw [hnorm, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro b _
  rw [fiberOrbit_degree, pow_one, fiber_shape F L lengths s₀ hn hJordan x hx u b]
  simp only [pointCoefficient, linearNormalPartition_val]
  rfl

local instance : Fintype (productNormal F lengths s₀) := Fintype.ofFinite _

include hs in
theorem productVector_theta_average (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (hdn : ∀ b, fiberDegree lengths s₀ b ≤ dimension lengths) :
    (Nat.card (productNormal F lengths s₀) : ℂ)⁻¹ *
      ∑ v : productNormal F lengths s₀, (productTheta F lengths s₀ p v⁻¹ : ℂ) *
        (FiniteDualGreenCoordinatesR3.linearBasis h hb F L (dimension lengths)).repr
          (productVector F L lengths s₀ hn hJordan x hx v P)
          (shiftedIndex F L lengths s₀ hJordan x v.val) =
      CenteredThetaPolynomialProductR6.Linear.polynomialAverage lengths s₀ F L hJordan p h hb
        (dimension lengths) hdn P := by
  unfold CenteredThetaPolynomialProductR6.Linear.polynomialAverage
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [productVector_coordinate F L lengths s₀ hn hJordan x hx v P h hb hs]

end Feit.CenteredLinearPolynomialCoordinatesR6
