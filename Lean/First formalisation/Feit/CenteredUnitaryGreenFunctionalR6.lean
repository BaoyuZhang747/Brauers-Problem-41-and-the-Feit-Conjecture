import Feit.CenteredUnitaryTwoAlphabetExpressionR6
import Feit.CenteredUnitaryScalarHeisenbergR6

/-! The original signed-unitary product U2 theta sum is a concrete linear
functional of the fixed two-alphabet polynomial. The actual K matrices,
embedding e, inverse-Frobenius index and global sign are unchanged. This gives
an eta_H pairing identity, not an evaluation or a Pieri-comparison premise. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe v
namespace Feit.CenteredUnitaryGreenFunctionalR6
open CenteredJordanSumR2 CenteredUnitaryScalarCentralizerR3
open CenteredUnitaryScalarCentralizerR6 CenteredUnitaryScalarPairR6
open CenteredUnitaryScalarHeisenbergR6 CenteredUnitaryScalarGreenSupportR6
open CenteredUnitaryTwoAlphabetExpressionR6 CenteredUnitaryFiltrationR2
open CenteredStandardUnitaryGroupR3 FiniteGreenMatrixValuesR3
open FiniteDualGreenCoordinatesR3 FiniteScalarFrobeniusOrbitsR3 FiniteTorusDualLabelsR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (x : normOneUnits F K hquad) (hx : x ≠ 1)

local instance : Finite (ProductFirst F K hquad lengths s₀) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (centralizer F K hquad lengths s₀ x 1 zero_lt_one) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Fintype (productNormal F K hquad lengths s₀) := Fintype.ofFinite _
local instance : Fintype (centralizerNormal F K hquad lengths s₀ x) := Fintype.ofFinite _
local instance : Fintype (centralizer F K hquad lengths s₀ x 1 zero_lt_one) := Fintype.ofFinite _

/-- Exact normal-pair change of variables, with the original descended theta. -/
theorem product_theta_average (f : centralizer F K hquad lengths s₀ x 1 zero_lt_one → ℂ) :
    (Nat.card (productNormal F K hquad lengths s₀) : ℂ)⁻¹ *
      ∑ u : productNormal F K hquad lengths s₀,
        (productTheta F K hquad lengths s₀ p u⁻¹ : ℂ) *
          f (upperEquiv F K hquad lengths s₀ x hx u.val) =
      ((etaH F K hquad lengths s₀ p x hx).degree : ℂ) *
        characterInnerProduct (etaH F K hquad lengths s₀ p x hx : _ → ℂ) f := by
  have hc := Nat.card_congr (normalEquiv F K hquad lengths s₀ x hx).toEquiv
  have hs : (∑ u : productNormal F K hquad lengths s₀,
      (productTheta F K hquad lengths s₀ p u⁻¹ : ℂ) *
        f (upperEquiv F K hquad lengths s₀ x hx u.val)) =
      ∑ u : centralizerNormal F K hquad lengths s₀ x,
        (centralizerTheta F K hquad lengths s₀ p x u⁻¹ : ℂ) * f u.val := by
    apply Fintype.sum_equiv (normalEquiv F K hquad lengths s₀ x hx).toEquiv
    intro u
    rw [← theta_transport F K hquad lengths s₀ p x hx u⁻¹, map_inv]
    rfl
  rw [hc, hs]
  exact original_theta_average F K hquad lengths s₀ p x hx f

variable (hp : ∀ s, 0 < lengths s)

omit p hx in
/-- Multiplication by the same norm-one scalar on the original unitary group. -/
def centralizerShifted (u : centralizer F K hquad lengths s₀ x 1 zero_lt_one) :
    unitarySubgroup F K hquad lengths :=
  ⟨CenteredUnitaryScalarElementR5.scalarHom F K hquad lengths s₀ x * u.val.val,
    (unitarySubgroup F K hquad lengths).mul_mem
      (normOneScalarHom_mem F K hquad lengths hp
        (CenteredUnitaryScalarElementR5.coordinates F K hquad s₀ x)).1
      u.val.property.1⟩

omit p in
theorem centralizerShifted_upper (u : ProductFirst F K hquad lengths s₀) :
    centralizerShifted F K hquad lengths s₀ x hp
      (upperEquiv F K hquad lengths s₀ x hx u) =
        shifted F K hquad lengths s₀ hp x u := rfl

variable (L : Type v) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v,v})
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

omit hx in
def coefficientFunctional :
    MultialphabetSymmetricCoordinatesR3.space ℂ
      (unitaryDegree F L (n := ∑ s, lengths s)) (∑ s, lengths s) (∑ s, lengths s) →ₗ[ℂ] ℂ :=
  (Nat.card (productNormal F K hquad lengths s₀) : ℂ)⁻¹ •
    ∑ u : productNormal F K hquad lengths s₀,
      (productTheta F K hquad lengths s₀ p u⁻¹ : ℂ) •
        (Finsupp.lapply (standardIndex F K L hquad e hJordan (∑ s, lengths s)
          (standardUnitaryEquiv F K hquad lengths
            (shifted F K hquad lengths s₀ hp x u.val)))).comp
              (unitaryBasis h hb F L (∑ s, lengths s)).repr.toLinearMap

omit hx in
theorem coefficientFunctional_apply (P) :
    coefficientFunctional F K hquad lengths s₀ p x hp L e hJordan h hb P =
      (Nat.card (productNormal F K hquad lengths s₀) : ℂ)⁻¹ *
        ∑ u : productNormal F K hquad lengths s₀,
          (productTheta F K hquad lengths s₀ p u⁻¹ : ℂ) *
            (unitaryBasis h hb F L (∑ s, lengths s)).repr P
              (standardIndex F K L hquad e hJordan (∑ s, lengths s)
                (standardUnitaryEquiv F K hquad lengths
                  (shifted F K hquad lengths s₀ hp x u.val))) := by
  simp [coefficientFunctional, LinearMap.sum_apply, smul_eq_mul]

omit hx in
theorem coefficientFunctional_basis (i) :
    coefficientFunctional F K hquad lengths s₀ p x hp L e hJordan h hb
      (unitaryBasis h hb F L (∑ s, lengths s) i) =
      (Nat.card (productNormal F K hquad lengths s₀) : ℂ)⁻¹ *
        ∑ u : productNormal F K hquad lengths s₀,
          if standardIndex F K L hquad e hJordan (∑ s, lengths s)
            (standardUnitaryEquiv F K hquad lengths
              (shifted F K hquad lengths s₀ hp x u.val)) = i
          then (productTheta F K hquad lengths s₀ p u⁻¹ : ℂ) else 0 := by
  rw [coefficientFunctional_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  simp [Finsupp.single_apply, eq_comm]

theorem twoAlphabet_etaH (lam : UnitaryLabels F L (∑ s, lengths s)) :
    coefficientFunctional F K hquad lengths s₀ p x hp L e hJordan h hb
      (unitaryTwoVector F K hquad L e (∑ s, lengths s)
        (dimension_pos lengths s₀ hp) x hx lam) =
      ((etaH F K hquad lengths s₀ p x hx).degree : ℂ) *
        characterInnerProduct (etaH F K hquad lengths s₀ p x hx : _ → ℂ)
          (fun u => FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan
            (∑ s, lengths s) lam (standardUnitaryEquiv F K hquad lengths
              (centralizerShifted F K hquad lengths s₀ x hp u))) := by
  rw [coefficientFunctional_apply]
  simp_rw [← shifted_unitaryValue_twoAlphabet F K hquad L e lengths s₀ hp hJordan h hb lam x hx]
  exact product_theta_average F K hquad lengths s₀ p x hx
    (fun u => FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan
      (∑ s, lengths s) lam (standardUnitaryEquiv F K hquad lengths
        (centralizerShifted F K hquad lengths s₀ x hp u)))

end Feit.CenteredUnitaryGreenFunctionalR6
