import Feit.FiniteTorusDomainSchurR6
import Feit.MatrixPrimaryDomainR6
import Feit.FiniteDualGreenMatrixValuesR4

/-! Domain covariance of the original full Green formulas. The numerator
and actual primary index undergo the same scalar-alphabet permutation; the
normalized Hall--Littlewood coordinate is therefore unchanged. This module
uses only the inherited general Hall--Littlewood and Jordan inputs. -/

noncomputable section
open scoped BigOperators Classical
universe u v w
namespace Feit.FiniteDualGreenDomainR6
open FiniteTorusDualLabelsR3 FiniteTorusDomainActionR6 FiniteTorusDomainSchurR6
open FiniteDualOrbitPowersR3 FiniteDualSchurPolynomialsR3 FiniteDualGreenCoordinatesR3
open FiniteDualGreenMatrixValuesR4 FiniteGreenMatrixValuesR3
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 FiniteFrobeniusPowerTransformR3
open FinitePrimaryBasisIndicesR3 NilpotentJordanBasisInputR3 MatrixPrimaryDomainR6

section Expressions
variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (a : MulAut Lˣ)

def linearLabels (hc : Commute (scalarFrobenius F L) a) (n : ℕ) :
    LinearLabels F L n ≃ LinearLabels F L n :=
  FiniteTorusDomainLabelsR6.labelsEquiv (scalarFrobenius F L) a hc (commonLevel n) n

def unitaryLabels (hc : Commute (inverseFrobenius F L) a) (n : ℕ) :
    UnitaryLabels F L n ≃ UnitaryLabels F L n :=
  FiniteTorusDomainLabelsR6.labelsEquiv (inverseFrobenius F L) a hc (commonLevel n) n

theorem linearExpression_domain (hc : Commute (scalarFrobenius F L) a)
    (n : ℕ) (lam : LinearLabels F L n) :
    FiniteTorusDomainFourierR6.outerMap (scalarFrobenius F L) a hc n
      (linearExpression F L n lam) =
      linearExpression F L n (linearLabels F L a hc n lam) :=
  product_domain L (scalarFrobenius F L) a hc (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    (linear_power_conditions F) (fun r hr => (linear_finite_periodic F L r hr).to_subtype)
    (commonLevel n) (commonLevel_pos n) n YoungDiagram.transpose lam

theorem unitaryExpression_domain (hc : Commute (inverseFrobenius F L) a)
    (n : ℕ) (lam : UnitaryLabels F L n) :
    FiniteTorusDomainFourierR6.outerMap (inverseFrobenius F L) a hc n
      (unitaryExpression F L n lam) =
      unitaryExpression F L n (unitaryLabels F L a hc n lam) :=
  signedProduct_domain L (inverseFrobenius F L) a hc (-(Nat.card F : ℤ)) (unitary_apply F L)
    (unitary_power_conditions F) (fun r hr => (unitary_finite_periodic F L r hr).to_subtype)
    (commonLevel n) (commonLevel_pos n) n YoungDiagram.transpose lam

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

theorem linearCoordinate_domain (hc : Commute (scalarFrobenius F L) a)
    (n : ℕ) (lam : LinearLabels F L n) (i : Index (linearDegree F L (n := n)) n) :
    linearCoordinate h hb F L n (linearLabels F L a hc n lam)
      (MultialphabetPermutationR6.indexMap (linearDegree F L) n n
        (scalarEquiv (scalarFrobenius F L) a hc n) (linearDegree_domain F L _ _ _) i) =
      linearCoordinate h hb F L n lam i := by
  have he : MultialphabetPermutationR6.permute (linearDegree F L) n n
      (scalarEquiv (scalarFrobenius F L) a hc n) (linearDegree_domain F L _ _ _)
      h hb (algebraMap ℚ ℂ) (fun o => (linearDegree_bounds F L o).1)
      (Nat.card F) (fieldCard_ne_zero F) (linearVector F L n lam) =
      linearVector F L n (linearLabels F L a hc n lam) := by
    apply Subtype.ext
    exact linearExpression_domain F L a hc n lam
  unfold linearCoordinate
  rw [← he]
  exact MultialphabetPermutationR6.coefficients_permute (linearDegree F L) n n
    (scalarEquiv (scalarFrobenius F L) a hc n) (linearDegree_domain F L _ _ _)
    h hb (algebraMap ℚ ℂ) (fun o => (linearDegree_bounds F L o).1)
    (Nat.card F) (fieldCard_ne_zero F) (linearVector F L n lam) i

theorem unitaryCoordinate_domain (hc : Commute (inverseFrobenius F L) a)
    (n : ℕ) (lam : UnitaryLabels F L n) (i : Index (unitaryDegree F L (n := n)) n) :
    unitaryCoordinate h hb F L n (unitaryLabels F L a hc n lam)
      (MultialphabetPermutationR6.indexMap (unitaryDegree F L) n n
        (scalarEquiv (inverseFrobenius F L) a hc n) (unitaryDegree_domain F L _ _ _) i) =
      unitaryCoordinate h hb F L n lam i := by
  have he : MultialphabetPermutationR6.permute (unitaryDegree F L) n n
      (scalarEquiv (inverseFrobenius F L) a hc n) (unitaryDegree_domain F L _ _ _)
      h hb (algebraMap ℚ ℂ) (fun o => (unitaryDegree_bounds F L o).1)
      (-(Nat.card F : ℚ)) (neg_ne_zero.mpr (fieldCard_ne_zero F)) (unitaryVector F L n lam) =
      unitaryVector F L n (unitaryLabels F L a hc n lam) := by
    apply Subtype.ext
    exact unitaryExpression_domain F L a hc n lam
  unfold unitaryCoordinate
  rw [← he]
  exact MultialphabetPermutationR6.coefficients_permute (unitaryDegree F L) n n
    (scalarEquiv (inverseFrobenius F L) a hc n) (unitaryDegree_domain F L _ _ _)
    h hb (algebraMap ℚ ℂ) (fun o => (unitaryDegree_bounds F L o).1)
    (-(Nat.card F : ℚ)) (neg_ne_zero.mpr (fieldCard_ne_zero F)) (unitaryVector F L n lam) i

end Expressions

section Linear
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInput.{u,max u v})
  {I : Type v} [Fintype I] [DecidableEq I]

theorem linearValue_coefficients (τ : F ≃+* F) (σ : L ≃+* L)
    (hs : ∀ x, σ (algebraMap F L x) = algebraMap F L (τ x))
    (lam : LinearLabels F L (Fintype.card I)) (g : (Matrix I I F)ˣ) :
    linearValue h hb F L hJordan
      (linearLabels F L (Units.mapEquiv σ.toMulEquiv) (units_commute_frobenius F L σ)
        (Fintype.card I) lam) (MatrixGraphFrobeniusR3.coefficients τ g) =
      linearValue h hb F L hJordan lam g := by
  unfold FiniteDualGreenMatrixValuesR4.linearValue
  rw [linearIndex_coefficients F L hJordan τ σ hs g]
  exact linearCoordinate_domain F L _ h hb _ _ lam _

theorem linearValue_inverseTranspose (lam : LinearLabels F L (Fintype.card I))
    (g : (Matrix I I F)ˣ) :
    linearValue h hb F L hJordan
      (linearLabels F L (MulEquiv.inv Lˣ) (inverse_commute_frobenius F L)
        (Fintype.card I) lam) (MatrixGraphFrobeniusR3.inverseTranspose g) =
      linearValue h hb F L hJordan lam g := by
  unfold FiniteDualGreenMatrixValuesR4.linearValue
  rw [linearIndex_inverseTranspose F L hJordan g]
  exact linearCoordinate_domain F L _ h hb _ _ lam _

end Linear
end Feit.FiniteDualGreenDomainR6
