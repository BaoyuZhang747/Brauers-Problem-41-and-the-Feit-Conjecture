import Feit.FiniteTorusCyclotomicPowersR6
import Feit.FiniteTorusCyclotomicLabelsR6
import Feit.FiniteTorusCommonLevelSchurR4

/-! The literal Newton/Jacobi--Trudi products over Qab, compared through
the fixed complex inclusion and through each actual Qab automorphism.
The existing transposition convention and global unitary sign are retained. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteTorusCyclotomicSchurR6
open MvPolynomial FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusCyclotomicOrbitsR6 FiniteTorusCyclotomicLabelsR6
open FiniteTorusCyclotomicPowersR6 FiniteNewtonDeterminantR3
open BoundedPermutationOrbitsR3

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r))
  (m : ℕ) (hm : 0 < m) (n : ℕ)

def schur (o : BoundedDualOrbits φ m ℂ n) (μ : YoungDiagram) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) cyclotomicClosure :=
  diagramExpression (power L φ Q hφ hQ m hm hfinite n o) μ

theorem map_schur (o : BoundedDualOrbits φ m ℂ n) (μ : YoungDiagram) :
    MvPolynomial.map inclusion.toRingHom (schur L φ Q hφ hQ hfinite m hm n o μ) =
      FiniteTorusCommonLevelSchurR4.schur L φ Q hφ hQ hfinite m hm n o μ := by
  change (MvPolynomial.mapAlgHom inclusion)
    (diagramExpression (power L φ Q hφ hQ m hm hfinite n o) μ) = _
  rw [map_diagramExpression]
  unfold FiniteTorusCommonLevelSchurR4.schur
  congr 1
  funext j
  exact map_power L φ Q hφ hQ m hm hfinite n o j

variable [Finite (fixedTorus φ m)]

theorem embedding_schur (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (o : BoundedDualOrbits φ m ℂ n) (μ : YoungDiagram) :
    MvPolynomial.map (embedding σ).toRingHom (schur L φ Q hφ hQ hfinite m hm n o μ) =
      FiniteTorusCommonLevelSchurR4.schur L φ Q hφ hQ hfinite m hm n
        (boundedEquiv φ m n σ o) μ := by
  change (MvPolynomial.mapAlgHom (embedding σ))
    (diagramExpression (power L φ Q hφ hQ m hm hfinite n o) μ) = _
  rw [map_diagramExpression]
  unfold FiniteTorusCommonLevelSchurR4.schur
  congr 1
  funext j
  exact embedding_power L φ Q hφ hQ m hm hfinite n σ o j

def product (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) cyclotomicClosure :=
  ∏ o, schur L φ Q hφ hQ hfinite m hm n o (τ (lam.val o))

def signedProduct (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) cyclotomicClosure :=
  (-1 : cyclotomicClosure) ^ FiniteTorusCommonLevelSchurR4.signExponent L φ m n τ lam •
    product L φ Q hφ hQ hfinite m hm n τ lam

theorem map_product (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    MvPolynomial.map inclusion.toRingHom (product L φ Q hφ hQ hfinite m hm n τ lam) =
      FiniteTorusCommonLevelSchurR4.product L φ Q hφ hQ hfinite m hm n τ lam := by
  classical
  simp only [product, FiniteTorusCommonLevelSchurR4.product, map_prod]
  exact Finset.prod_congr rfl (fun o _ => map_schur L φ Q hφ hQ hfinite m hm n o _)

theorem embedding_product (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    MvPolynomial.map (embedding σ).toRingHom (product L φ Q hφ hQ hfinite m hm n τ lam) =
      FiniteTorusCommonLevelSchurR4.product L φ Q hφ hQ hfinite m hm n τ
        (labelsEquiv φ m n σ lam) := by
  classical
  calc
    _ = ∏ o, FiniteTorusCommonLevelSchurR4.schur L φ Q hφ hQ hfinite m hm n
        (boundedEquiv φ m n σ o) (τ (lam.val o)) := by
      simp only [product, map_prod]
      exact Finset.prod_congr rfl
        (fun o _ => embedding_schur L φ Q hφ hQ hfinite m hm n σ o _)
    _ = _ := by
      have he := Equiv.prod_comp (boundedEquiv φ m n σ)
        (fun o => FiniteTorusCommonLevelSchurR4.schur L φ Q hφ hQ hfinite m hm n o
          (τ ((labelsEquiv φ m n σ lam).val o)))
      simp only [labelsEquiv_apply] at he
      exact he

theorem signExponent_galois (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    FiniteTorusCommonLevelSchurR4.signExponent L φ m n τ (labelsEquiv φ m n σ lam) =
      FiniteTorusCommonLevelSchurR4.signExponent L φ m n τ lam := by
  classical
  unfold FiniteTorusCommonLevelSchurR4.signExponent
  congr 1
  have he := Equiv.sum_comp (boundedEquiv φ m n σ)
    (fun o => degree φ m ℂ n o *
      FiniteGreenAlphabetR3.partitionStatistic (τ ((labelsEquiv φ m n σ lam).val o)))
  simp only [labelsEquiv_apply, boundedEquiv_degree] at he
  exact he.symm

theorem map_signedProduct (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    MvPolynomial.map inclusion.toRingHom
      (signedProduct L φ Q hφ hQ hfinite m hm n τ lam) =
      FiniteTorusCommonLevelSchurR4.signedProduct L φ Q hφ hQ hfinite m hm n τ lam := by
  unfold signedProduct FiniteTorusCommonLevelSchurR4.signedProduct
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_pow, map_neg, map_one]
  rw [map_product]

theorem embedding_signedProduct (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ n) :
    MvPolynomial.map (embedding σ).toRingHom
      (signedProduct L φ Q hφ hQ hfinite m hm n τ lam) =
      FiniteTorusCommonLevelSchurR4.signedProduct L φ Q hφ hQ hfinite m hm n τ
        (labelsEquiv φ m n σ lam) := by
  unfold signedProduct FiniteTorusCommonLevelSchurR4.signedProduct
  rw [signExponent_galois]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_pow, map_neg, map_one]
  rw [embedding_product]

end Feit.FiniteTorusCyclotomicSchurR6
