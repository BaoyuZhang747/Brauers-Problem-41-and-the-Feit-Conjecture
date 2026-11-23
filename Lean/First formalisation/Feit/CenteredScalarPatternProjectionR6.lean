import Feit.MultialphabetPatternProjectionR6
import Feit.CenteredLinearPolynomialCoordinatesR6
import Feit.CenteredUnitaryPolynomialCoordinatesR6
import Feit.CenteredScalarGreenFunctionalR6
import Feit.CenteredUnitaryGreenFunctionalR6

/-! Every original shifted scalar-block index has the same literal alphabet
degree pattern.  Thus the original GL/GU theta functional depends only on
that actual component of its input polynomial.  No equality between a full
source numerator and a single component is asserted. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CenteredScalarPatternProjectionR6
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5
open WeightedZeroGradeBlocksR3 CenteredThetaPolynomialProductR6
open MultialphabetPatternProjectionR6 FiniteScalarFrobeniusOrbitsR3

namespace Linear
open CenteredScalarCentralizerPairR6 CenteredLinearPolynomialCoordinatesR6
open CenteredScalarProductCoordinatesR6.Linear
open CenteredScalarFactorNormalizationR6.Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hn : 1 ≤ dimension lengths)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : Fˣ) (hx : x ≠ 1)

include hn hx in
theorem shifted_pattern (u v : productNormal F lengths s₀) :
    (shiftedIndex F L lengths s₀ hJordan x u.val).1 =
      (shiftedIndex F L lengths s₀ hJordan x v.val).1 := by
  apply Subtype.ext
  funext o
  apply Fin.ext
  by_cases he : o ∈ Set.range (fiberOrbit F L lengths s₀ hn x)
  · obtain ⟨b, rfl⟩ := he
    rw [fiber_degree F L lengths s₀ hn hJordan x hx u b,
      fiber_degree F L lengths s₀ hn hJordan x hx v b]
  · rw [inactive_degree F L lengths s₀ hn hJordan x u o he,
      inactive_degree F L lengths s₀ hn hJordan x v o he]

def component (P : MultialphabetSymmetricCoordinatesR3.space ℂ
    (linearDegree F L (n := dimension lengths)) (dimension lengths) (dimension lengths)) :=
  select ℂ (linearDegree F L) (dimension lengths) (dimension lengths)
    (shiftedIndex F L lengths s₀ hJordan x (1 : productNormal F lengths s₀).val).1 P

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

include hn hx in
theorem coefficientFunctional_component
    (P : MultialphabetSymmetricCoordinatesR3.space ℂ
      (linearDegree F L (n := dimension lengths)) (dimension lengths) (dimension lengths)) :
    CenteredScalarGreenFunctionalR6.coefficientFunctional F lengths s₀ p x L hJordan h hb
      (component F L lengths s₀ hJordan x P) =
    CenteredScalarGreenFunctionalR6.coefficientFunctional F lengths s₀ p x L hJordan h hb P := by
  rw [CenteredScalarGreenFunctionalR6.coefficientFunctional_apply,
    CenteredScalarGreenFunctionalR6.coefficientFunctional_apply]
  apply congrArg (fun z : ℂ => (Nat.card (productNormal F lengths s₀) : ℂ)⁻¹ * z)
  apply Finset.sum_congr rfl
  intro u _
  apply congrArg (fun z : ℂ => (productTheta F lengths s₀ p u⁻¹ : ℂ) * z)
  have hc := normalized_repr_select ℂ (linearDegree F L)
    (dimension lengths) (dimension lengths) h hb
    (fun o => (linearDegree_bounds F L o).1) (algebraMap ℚ ℂ)
    (Nat.card F) (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F)
    (shiftedIndex F L lengths s₀ hJordan x (1 : productNormal F lengths s₀).val).1
    P (shiftedIndex F L lengths s₀ hJordan x u.val)
  rw [if_pos (shifted_pattern F L lengths s₀ hn hJordan x hx u 1)] at hc
  exact hc

end Linear

namespace Unitary
open CenteredUnitaryScalarPairR6 CenteredUnitaryPolynomialCoordinatesR6
open CenteredScalarProductCoordinatesR6.Unitary
open CenteredScalarFactorNormalizationR6.Unitary CenteredUnitaryScalarCentralizerR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (L : Type) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (e : K →ₐ[F] L)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hp : ∀ s, 0 < lengths s)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : normOneUnits F K hquad) (hx : x ≠ 1)

include hx in
theorem shifted_pattern (u v : productNormal F K hquad lengths s₀) :
    (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u.val).1 =
      (shiftedIndex F K hquad L e lengths s₀ hp hJordan x v.val).1 := by
  apply Subtype.ext
  funext o
  apply Fin.ext
  by_cases he : o ∈ Set.range (fiberOrbit F K hquad L e lengths s₀ hp x)
  · obtain ⟨b, rfl⟩ := he
    rw [fiber_degree F K hquad L e lengths s₀ hp hJordan x hx u b,
      fiber_degree F K hquad L e lengths s₀ hp hJordan x hx v b]
  · rw [inactive_degree F K hquad L e lengths s₀ hp hJordan x u o he,
      inactive_degree F K hquad L e lengths s₀ hp hJordan x v o he]

def component (P : MultialphabetSymmetricCoordinatesR3.space ℂ
    (unitaryDegree F L (n := dimension lengths)) (dimension lengths) (dimension lengths)) :=
  select ℂ (unitaryDegree F L) (dimension lengths) (dimension lengths)
    (shiftedIndex F K hquad L e lengths s₀ hp hJordan x
      (1 : productNormal F K hquad lengths s₀).val).1 P

local instance : Finite (ProductFirst F K hquad lengths s₀) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Fintype (productNormal F K hquad lengths s₀) := Fintype.ofFinite _

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

include hx in
theorem coefficientFunctional_component
    (P : MultialphabetSymmetricCoordinatesR3.space ℂ
      (unitaryDegree F L (n := dimension lengths)) (dimension lengths) (dimension lengths)) :
    CenteredUnitaryGreenFunctionalR6.coefficientFunctional F K hquad lengths s₀ p x hp L e hJordan h hb
      (component F K hquad L e lengths s₀ hp hJordan x P) =
    CenteredUnitaryGreenFunctionalR6.coefficientFunctional F K hquad lengths s₀ p x hp L e hJordan h hb P := by
  rw [CenteredUnitaryGreenFunctionalR6.coefficientFunctional_apply,
    CenteredUnitaryGreenFunctionalR6.coefficientFunctional_apply]
  apply congrArg (fun z : ℂ => (Nat.card (productNormal F K hquad lengths s₀) : ℂ)⁻¹ * z)
  apply Finset.sum_congr rfl
  intro u _
  apply congrArg (fun z : ℂ => (productTheta F K hquad lengths s₀ p u⁻¹ : ℂ) * z)
  have hc := normalized_repr_select ℂ (unitaryDegree F L)
    (dimension lengths) (dimension lengths) h hb
    (fun o => (unitaryDegree_bounds F L o).1) (algebraMap ℚ ℂ)
    (-(Nat.card F : ℚ)) (neg_ne_zero.mpr (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F))
    (shiftedIndex F K hquad L e lengths s₀ hp hJordan x
      (1 : productNormal F K hquad lengths s₀).val).1
    P (shiftedIndex F K hquad L e lengths s₀ hp hJordan x u.val)
  rw [if_pos (shifted_pattern F K hquad L e lengths s₀ hp hJordan x hx u 1)] at hc
  exact hc

end Unitary
end Feit.CenteredScalarPatternProjectionR6
