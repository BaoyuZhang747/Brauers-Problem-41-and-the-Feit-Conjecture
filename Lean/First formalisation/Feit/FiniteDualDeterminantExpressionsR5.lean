import Feit.FiniteTorusDeterminantPowersR5
import Feit.FiniteTorusDeterminantLabelsR5
import Feit.FiniteTorusCommonLevelSchurR4

/-! Exact determinant covariance of the literal full-dual Fourier--Schur
expressions. The proved diagonal scalar-alphabet action passes through the
actual Newton/Jacobi--Trudi construction and actual finite products. Inverse
label pullback, the Weyl-label transpose and the unitary sign are retained.
This is polynomial covariance, without a matrix-character comparison input. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteDualDeterminantExpressionsR5
open MvPolynomial FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open FiniteTorusDualLabelsR3 FiniteTorusDeterminantOrbitsR5 FiniteTorusDeterminantLabelsR5
open FiniteTorusDeterminantFourierR5 FiniteTorusDeterminantPowersR5
open FiniteTorusCommonLevelSchurR4 FiniteNewtonDeterminantR3

section Generic
variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r))
  (m : ℕ) (hm : 0 < m) (n : ℕ) (ell : Characters φ 1 ℂ)

theorem schur_twist (o : BoundedDualOrbits φ m ℂ n) (μ : YoungDiagram) :
    scalarMap φ n ℂ ell (schur L φ Q hφ hQ hfinite m hm n o μ) =
      schur L φ Q hφ hQ hfinite m hm n (boundedEquiv φ m ℂ n ell o) μ := by
  change ((scalarMap φ n ℂ ell).restrictScalars ℚ)
    (diagramExpression (FiniteDualOrbitPowersR3.power L φ Q hφ hQ m hm hfinite n o) μ) = _
  rw [map_diagramExpression]
  unfold schur
  congr 1
  funext j
  exact power_twist L φ Q hφ hQ m hm n ell hfinite o j

variable [Finite (fixedTorus φ m)]

theorem product_twist (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    scalarMap φ n ℂ ell (product L φ Q hφ hQ hfinite m hm n τ lam) =
      product L φ Q hφ hQ hfinite m hm n τ (labelsEquiv φ m ℂ n ell lam) := by
  classical
  calc
    _ = ∏ o, schur L φ Q hφ hQ hfinite m hm n
        (boundedEquiv φ m ℂ n ell o) (τ (lam.val o)) := by
      simp only [product, map_prod]
      apply Finset.prod_congr rfl
      intro o _
      exact schur_twist L φ Q hφ hQ hfinite m hm n ell o _
    _ = _ := by
      have he := Equiv.prod_comp (boundedEquiv φ m ℂ n ell)
        (fun o => schur L φ Q hφ hQ hfinite m hm n o (τ ((labelsEquiv φ m ℂ n ell lam).val o)))
      simp only [labelsEquiv_apply] at he
      exact he

theorem signExponent_twist (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    signExponent L φ m n τ (labelsEquiv φ m ℂ n ell lam) = signExponent L φ m n τ lam := by
  classical
  unfold signExponent
  congr 1
  have he := Equiv.sum_comp (boundedEquiv φ m ℂ n ell)
    (fun o => degree φ m ℂ n o *
      FiniteGreenAlphabetR3.partitionStatistic (τ ((labelsEquiv φ m ℂ n ell lam).val o)))
  simp only [labelsEquiv_apply, boundedEquiv_degree] at he
  exact he.symm

theorem signedProduct_twist (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    scalarMap φ n ℂ ell (signedProduct L φ Q hφ hQ hfinite m hm n τ lam) =
      signedProduct L φ Q hφ hQ hfinite m hm n τ (labelsEquiv φ m ℂ n ell lam) := by
  unfold signedProduct
  rw [map_smul, product_twist, signExponent_twist]

end Generic

section Concrete
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 FiniteFrobeniusPowerTransformR3
open FiniteDualOrbitPowersR3 FiniteDualSchurPolynomialsR3
variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

theorem linearExpression_twist (ell : Characters (scalarFrobenius F L) 1 ℂ)
    (lam : LinearLabels F L n) :
    scalarMap (scalarFrobenius F L) n ℂ ell (linearExpression F L n lam) =
      linearExpression F L n (linearLabels F L n ell lam) :=
  product_twist L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    (linear_power_conditions F) (fun r hr => (linear_finite_periodic F L r hr).to_subtype)
    (commonLevel n) (commonLevel_pos n) n ell YoungDiagram.transpose lam

theorem unitaryExpression_twist (ell : Characters (inverseFrobenius F L) 1 ℂ)
    (lam : UnitaryLabels F L n) :
    scalarMap (inverseFrobenius F L) n ℂ ell (unitaryExpression F L n lam) =
      unitaryExpression F L n (unitaryLabels F L n ell lam) :=
  signedProduct_twist L (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_apply F L)
    (unitary_power_conditions F) (fun r hr => (unitary_finite_periodic F L r hr).to_subtype)
    (commonLevel n) (commonLevel_pos n) n ell YoungDiagram.transpose lam

end Concrete
end Feit.FiniteDualDeterminantExpressionsR5
