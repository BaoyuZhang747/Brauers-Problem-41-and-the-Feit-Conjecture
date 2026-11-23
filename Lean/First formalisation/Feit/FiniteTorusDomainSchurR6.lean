import Feit.FiniteTorusDomainPowersR6
import Feit.FiniteTorusDomainLabelsR6
import Feit.FiniteTorusCommonLevelSchurR4

/-! Domain covariance of actual Fourier--Schur products. The same
scalar-alphabet permutation and inverse character pullback occur throughout;
the actual GU sign is preserved by the derived dual degree permutation. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteTorusDomainSchurR6
open MvPolynomial FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusDomainActionR6 FiniteTorusDomainLabelsR6
open FiniteTorusDomainFourierR6 FiniteTorusDomainPowersR6 FiniteTorusCommonLevelSchurR4
open FiniteNewtonDeterminantR3

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ a : MulAut Lˣ) (hc : Commute φ a) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r))
  (m : ℕ) (hm : 0 < m) (n : ℕ)

theorem schur_domain (o : BoundedDualOrbits φ m ℂ n) (μ : YoungDiagram) :
    outerMap φ a hc n (schur L φ Q hφ hQ hfinite m hm n o μ) =
      schur L φ Q hφ hQ hfinite m hm n (dualEquiv φ a hc ℂ m n o) μ := by
  change ((outerMap φ a hc n).restrictScalars ℚ)
    (diagramExpression (FiniteDualOrbitPowersR3.power L φ Q hφ hQ m hm hfinite n o) μ) = _
  rw [map_diagramExpression]
  unfold schur
  congr 1
  funext j
  exact power_domain L φ a hc Q hφ hQ m hm n hfinite o j

variable [Finite (fixedTorus φ m)]

theorem product_domain (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    outerMap φ a hc n (product L φ Q hφ hQ hfinite m hm n τ lam) =
      product L φ Q hφ hQ hfinite m hm n τ (labelsEquiv φ a hc m n lam) := by
  classical
  calc
    _ = ∏ o, schur L φ Q hφ hQ hfinite m hm n (dualEquiv φ a hc ℂ m n o) (τ (lam.val o)) := by
      simp only [product, map_prod]
      apply Finset.prod_congr rfl
      intro o _
      exact schur_domain L φ a hc Q hφ hQ hfinite m hm n o _
    _ = _ := by
      have he := Equiv.prod_comp (dualEquiv φ a hc ℂ m n)
        (fun o => schur L φ Q hφ hQ hfinite m hm n o (τ ((labelsEquiv φ a hc m n lam).val o)))
      simp only [labelsEquiv_apply] at he
      exact he

theorem signExponent_domain (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    signExponent L φ m n τ (labelsEquiv φ a hc m n lam) = signExponent L φ m n τ lam := by
  classical
  unfold signExponent
  congr 1
  have he := Equiv.sum_comp (dualEquiv φ a hc ℂ m n)
    (fun o => degree φ m ℂ n o *
      FiniteGreenAlphabetR3.partitionStatistic (τ ((labelsEquiv φ a hc m n lam).val o)))
  simp only [labelsEquiv_apply, dualEquiv_degree] at he
  exact he.symm

theorem signedProduct_domain (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    outerMap φ a hc n (signedProduct L φ Q hφ hQ hfinite m hm n τ lam) =
      signedProduct L φ Q hφ hQ hfinite m hm n τ (labelsEquiv φ a hc m n lam) := by
  unfold signedProduct
  rw [signExponent_domain]
  rw [map_smul, product_domain]

end Feit.FiniteTorusDomainSchurR6
