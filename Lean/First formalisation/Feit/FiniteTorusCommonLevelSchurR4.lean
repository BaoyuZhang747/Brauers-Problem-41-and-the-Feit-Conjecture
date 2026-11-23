import Feit.FiniteTorusCommonLevelPowersR4
import Feit.FiniteDualSchurPolynomialsR3

/-! Literal Newton/Jacobi--Trudi products at an arbitrary finite common
torus level, and their equality under the actual norm-induced label map.
The partition transformation is instantiated by identity or transpose;
the power family is always the already constructed genuine Fourier family. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteTorusCommonLevelSchurR4
open MvPolynomial FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusCommonLevelOrbitsR3 FiniteTorusCommonLevelLabelsR3
open FiniteTorusCommonLevelPowersR4 FiniteDualOrbitPowersR3
open BoundedPermutationOrbitsR3 FiniteNewtonDeterminantR3

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r))

def schur (m : ℕ) (hm : 0 < m) (n : ℕ)
    (o : BoundedDualOrbits φ m ℂ n) (μ : YoungDiagram) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) ℂ :=
  diagramExpression (power L φ Q hφ hQ m hm hfinite n o) μ

def product (m : ℕ) (hm : 0 < m) (n : ℕ) [Finite (fixedTorus φ m)]
    (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) ℂ :=
  ∏ o, schur L φ Q hφ hQ hfinite m hm n o (τ (lam.val o))

def signExponent (m n : ℕ) [Finite (fixedTorus φ m)]
    (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) : ℕ :=
  n / 2 + ∑ o, FiniteTorusDualLabelsR3.degree φ m ℂ n o *
    FiniteGreenAlphabetR3.partitionStatistic (τ (lam.val o))

def signedProduct (m : ℕ) (hm : 0 < m) (n : ℕ) [Finite (fixedTorus φ m)]
    (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) ℂ :=
  (-1 : ℂ) ^ signExponent L φ m n τ lam • product L φ Q hφ hQ hfinite m hm n τ lam

variable (m M n : ℕ) (hm : 0 < m) (hM : 0 < M) (hdiv : m ∣ M)
  (hcover : ∀ d : ℕ, 0 < d → d ≤ n → d ∣ m)

theorem schur_boundedEquiv (o : BoundedDualOrbits φ m ℂ n) (μ : YoungDiagram) :
    schur L φ Q hφ hQ hfinite M hM n
      (boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover o) μ =
      schur L φ Q hφ hQ hfinite m hm n o μ := by
  unfold schur
  congr 1
  funext j
  exact power_boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover hfinite o j

variable [Finite (fixedTorus φ m)] [Finite (fixedTorus φ M)]

theorem product_labelsEquiv (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    product L φ Q hφ hQ hfinite M hM n τ
      (labelsEquiv L φ Q hφ hQ m M n hm hM hdiv hcover lam) =
      product L φ Q hφ hQ hfinite m hm n τ lam := by
  classical
  unfold product
  rw [← Equiv.prod_comp (boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover)]
  apply Finset.prod_congr rfl
  intro o _
  rw [labelsEquiv_apply, schur_boundedEquiv]

theorem signExponent_labelsEquiv (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    signExponent L φ M n τ (labelsEquiv L φ Q hφ hQ m M n hm hM hdiv hcover lam) =
      signExponent L φ m n τ lam := by
  classical
  unfold signExponent
  congr 1
  rw [← Equiv.sum_comp (boundedEquiv L φ Q hφ hQ m M n hm hM hdiv hcover)]
  apply Finset.sum_congr rfl
  intro o _
  rw [labelsEquiv_apply, boundedEquiv_degree]

theorem signedProduct_labelsEquiv (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    signedProduct L φ Q hφ hQ hfinite M hM n τ
      (labelsEquiv L φ Q hφ hQ m M n hm hM hdiv hcover lam) =
      signedProduct L φ Q hφ hQ hfinite m hm n τ lam := by
  unfold signedProduct
  rw [signExponent_labelsEquiv, product_labelsEquiv]

end Feit.FiniteTorusCommonLevelSchurR4
