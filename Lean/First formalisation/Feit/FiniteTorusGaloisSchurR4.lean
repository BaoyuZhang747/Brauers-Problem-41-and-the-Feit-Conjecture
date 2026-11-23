import Feit.FiniteTorusGaloisPowersR4
import Feit.FiniteTorusGaloisLabelsR4
import Feit.FiniteTorusCommonLevelSchurR4

/-! Exact Galois covariance of the literal Fourier--Schur products.
The actual label is inverse pullback along the actual character coefficient
action. Both the partition transform and the GU global sign are retained. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteTorusGaloisSchurR4
open MvPolynomial FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusGaloisOrbitsR4 FiniteTorusGaloisLabelsR4
open FiniteTorusGaloisPowersR4 FiniteTorusCommonLevelSchurR4
open FiniteNewtonDeterminantR3

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r))
  (m : ℕ) (hm : 0 < m) (n : ℕ) (σ : ℂ ≃ₐ[ℚ] ℂ)

theorem schur_galois (o : BoundedDualOrbits φ m ℂ n) (μ : YoungDiagram) :
    MvPolynomial.map σ.toRingHom (schur L φ Q hφ hQ hfinite m hm n o μ) =
      schur L φ Q hφ hQ hfinite m hm n (boundedEquiv φ m n σ o) μ := by
  change (MvPolynomial.mapAlgHom σ.toAlgHom)
    (diagramExpression (FiniteDualOrbitPowersR3.power L φ Q hφ hQ m hm hfinite n o) μ) = _
  rw [map_diagramExpression]
  unfold schur
  congr 1
  funext j
  exact power_galois L φ Q hφ hQ m hm n σ hfinite o j

variable [Finite (fixedTorus φ m)]

theorem product_galois (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    MvPolynomial.map σ.toRingHom (product L φ Q hφ hQ hfinite m hm n τ lam) =
      product L φ Q hφ hQ hfinite m hm n τ (labelsEquiv φ m n σ lam) := by
  classical
  calc
    _ = ∏ o, schur L φ Q hφ hQ hfinite m hm n (boundedEquiv φ m n σ o) (τ (lam.val o)) := by
      simp only [product, map_prod]
      apply Finset.prod_congr rfl
      intro o _
      exact schur_galois L φ Q hφ hQ hfinite m hm n σ o _
    _ = _ := by
      have he := Equiv.prod_comp (boundedEquiv φ m n σ)
        (fun o => schur L φ Q hφ hQ hfinite m hm n o (τ ((labelsEquiv φ m n σ lam).val o)))
      simp only [labelsEquiv_apply] at he
      exact he

theorem signExponent_galois (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    signExponent L φ m n τ (labelsEquiv φ m n σ lam) = signExponent L φ m n τ lam := by
  classical
  unfold signExponent
  congr 1
  have he := Equiv.sum_comp (boundedEquiv φ m n σ)
    (fun o => degree φ m ℂ n o *
      FiniteGreenAlphabetR3.partitionStatistic (τ ((labelsEquiv φ m n σ lam).val o)))
  simp only [labelsEquiv_apply, boundedEquiv_degree] at he
  exact he.symm

theorem signedProduct_galois (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    MvPolynomial.map σ.toRingHom (signedProduct L φ Q hφ hQ hfinite m hm n τ lam) =
      signedProduct L φ Q hφ hQ hfinite m hm n τ (labelsEquiv φ m n σ lam) := by
  unfold signedProduct
  rw [signExponent_galois]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_pow, map_neg, map_one]
  rw [product_galois]

end Feit.FiniteTorusGaloisSchurR4
