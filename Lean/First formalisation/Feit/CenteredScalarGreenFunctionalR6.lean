import Feit.CenteredScalarTwoAlphabetExpressionR6
import Feit.CenteredScalarCentralizerHeisenbergR6

/-! The actual product U2 theta sum defines a linear functional on the fixed
Hall--Littlewood coordinate space. Transport through the proved normal-pair
equivalence identifies its two-alphabet value with the constructed eta_H
pairing at the original shifted matrices. No coefficient evaluation or
one-letter/Pieri comparison is supplied. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe v
namespace Feit.CenteredScalarGreenFunctionalR6
open CenteredJordanSumR2 CenteredLinearScalarCentralizerR5
open CenteredLinearScalarElementR5 CenteredScalarCentralizerPairR6
open CenteredScalarCentralizerHeisenbergR6 CenteredScalarTwoAlphabetExpressionR6
open FiniteDualGreenCoordinatesR3 FiniteScalarFrobeniusOrbitsR3
open FiniteTorusDualLabelsR3 FinitePrimaryBasisIndicesR3

variable (F : Type) [Field F] [Finite F]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (x : Fˣ) (hx : x ≠ 1)

local instance : Fintype (productNormal F lengths s₀) := Fintype.ofFinite _
local instance : Fintype (centralizerNormal F lengths s₀ x) := Fintype.ofFinite _
local instance : Fintype (centralizer F lengths s₀ x 1 zero_lt_one) := Fintype.ofFinite _

/-- Exact change of variables for the original theta, valid for any function. -/
theorem product_theta_average (f : centralizer F lengths s₀ x 1 zero_lt_one → ℂ) :
    (Nat.card (productNormal F lengths s₀) : ℂ)⁻¹ *
      ∑ u : productNormal F lengths s₀, (productTheta F lengths s₀ p u⁻¹ : ℂ) *
        f (upperEquiv F lengths s₀ x hx u.val) =
      ((etaH F lengths s₀ p x hx).degree : ℂ) *
        characterInnerProduct (etaH F lengths s₀ p x hx : _ → ℂ) f := by
  have hc := Nat.card_congr (normalEquiv F lengths s₀ x hx).toEquiv
  have hs : (∑ u : productNormal F lengths s₀,
      (productTheta F lengths s₀ p u⁻¹ : ℂ) * f (upperEquiv F lengths s₀ x hx u.val)) =
      ∑ u : centralizerNormal F lengths s₀ x,
        (centralizerTheta F lengths s₀ p x u⁻¹ : ℂ) * f u.val := by
    apply Fintype.sum_equiv (normalEquiv F lengths s₀ x hx).toEquiv
    intro u
    rw [← theta_transport F lengths s₀ p x hx u⁻¹, map_inv]
    rfl
  rw [hc, hs]
  exact original_theta_average F lengths s₀ p x hx f

variable (L : Type v) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v,v})
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

omit hx in
/-- A literal weighted sum of the fixed coordinate maps at actual matrices. -/
def coefficientFunctional :
    MultialphabetSymmetricCoordinatesR3.space ℂ
      (linearDegree F L (n := Fintype.card (Index lengths)))
      (Fintype.card (Index lengths)) (Fintype.card (Index lengths)) →ₗ[ℂ] ℂ :=
  (Nat.card (productNormal F lengths s₀) : ℂ)⁻¹ •
    ∑ u : productNormal F lengths s₀, (productTheta F lengths s₀ p u⁻¹ : ℂ) •
      (Finsupp.lapply (linearIndex F L hJordan
        (scalarHom F lengths s₀ x * (blockHom F lengths s₀ u.val).val))).comp
          (linearBasis h hb F L (Fintype.card (Index lengths))).repr.toLinearMap

omit hx in
theorem coefficientFunctional_apply (P) :
    coefficientFunctional F lengths s₀ p x L hJordan h hb P =
      (Nat.card (productNormal F lengths s₀) : ℂ)⁻¹ *
        ∑ u : productNormal F lengths s₀, (productTheta F lengths s₀ p u⁻¹ : ℂ) *
          (linearBasis h hb F L (Fintype.card (Index lengths))).repr P
            (linearIndex F L hJordan
              (scalarHom F lengths s₀ x * (blockHom F lengths s₀ u.val).val)) := by
  simp [coefficientFunctional, LinearMap.sum_apply, smul_eq_mul]

omit hx in
/-- Each basis value is the original theta sum over its actual primary-index fibre. -/
theorem coefficientFunctional_basis (i) :
    coefficientFunctional F lengths s₀ p x L hJordan h hb
      (linearBasis h hb F L (Fintype.card (Index lengths)) i) =
      (Nat.card (productNormal F lengths s₀) : ℂ)⁻¹ *
        ∑ u : productNormal F lengths s₀,
          if linearIndex F L hJordan
            (scalarHom F lengths s₀ x * (blockHom F lengths s₀ u.val).val) = i
          then (productTheta F lengths s₀ p u⁻¹ : ℂ) else 0 := by
  rw [coefficientFunctional_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  simp [Finsupp.single_apply, eq_comm]

/-- The explicit two-alphabet polynomial is connected to the genuine eta_H
pairing, with the same original shifted Green function throughout. -/
theorem twoAlphabet_etaH (hcard : 1 ≤ Fintype.card (Index lengths))
    (lam : LinearLabels F L (Fintype.card (Index lengths))) :
    coefficientFunctional F lengths s₀ p x L hJordan h hb
      (linearTwoVector F L (Fintype.card (Index lengths)) hcard x hx lam) =
      ((etaH F lengths s₀ p x hx).degree : ℂ) *
        characterInnerProduct (etaH F lengths s₀ p x hx : _ → ℂ)
          (fun u => FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan lam
            (scalarHom F lengths s₀ x * u.val.val)) := by
  rw [coefficientFunctional_apply]
  simp_rw [← shifted_linearValue_twoAlphabet F L h hb lengths s₀ hJordan hcard lam x hx]
  exact product_theta_average F lengths s₀ p x hx
    (fun u => FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan lam
      (scalarHom F lengths s₀ x * u.val.val))

end Feit.CenteredScalarGreenFunctionalR6
