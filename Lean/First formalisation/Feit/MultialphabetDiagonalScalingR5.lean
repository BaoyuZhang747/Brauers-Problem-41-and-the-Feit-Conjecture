import Feit.MultialphabetNormalizedBaseChangeR3

/-! Literal per-alphabet diagonal substitution on the actual homogeneous
Hall--Littlewood factors and normalized characteristic basis. Homogeneity
gives the exact scalar, and the genuine finite basis expansion gives the
subspace map and its coordinate formula. The original integral divisibility
and basis inputs remain explicit. No covariance or preservation input is
introduced. The scalars need not be nonzero. -/

noncomputable section
open scoped BigOperators
namespace Feit.MultialphabetDiagonalScalingR5
open MvPolynomial MultialphabetHallLittlewoodBasisR3
open MultialphabetSymmetricCoordinatesR3 MultialphabetNormalizedBaseChangeR3

section Homogeneous
variable {A B X : Type*} [CommRing A] [CommRing B] [Algebra A B]

theorem aeval_uniform_mul {d : ℕ} (p : MvPolynomial X A)
    (hp : p.IsHomogeneous d) (c : B) (x : X → B) :
    aeval (fun j => c * x j) p = c ^ d * aeval x p := by
  classical
  rw [← p.support_sum_monomial_coeff]
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [aeval_monomial, Finsupp.prod, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support ha]
  ring
end Homogeneous

section Diagonal
variable {O R : Type*} [CommRing R] {n : ℕ}

/-- Multiply every variable in alphabet o by the same literal scalar c o. -/
def diagonalMap (c : O → R) :
    MvPolynomial (O × Fin n) R →ₐ[R] MvPolynomial (O × Fin n) R :=
  aeval (fun v => c v.1 • X v)

@[simp] theorem diagonalMap_X (c : O → R) (v : O × Fin n) :
    diagonalMap c (X v) = c v.1 • X v := by
  exact aeval_X _ _

theorem diagonalMap_rename_homogeneous (c : O → R) (o : O)
    {d : ℕ} (p : MvPolynomial (Fin n) R) (hp : p.IsHomogeneous d) :
    diagonalMap c (rename (fun j => (o,j)) p) =
      c o ^ d • rename (fun j => (o,j)) p := by
  unfold diagonalMap
  rw [aeval_rename]
  change aeval (fun j : Fin n => c o • X (o,j)) p = _
  simp only [MvPolynomial.smul_eq_C_mul]
  rw [aeval_uniform_mul p hp (C (c o)) (fun j => X (o,j)), ← map_pow]
  simp only [rename_eq_aeval, Function.comp_def]

theorem diagonalMap_hallLittlewood
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (f : HallLittlewoodFractionR3.Coeff →+* R) (c : O → R) (o : O)
    {d : ℕ} (μ : FiniteHomogeneousSymmetricR3.Shapes n d) :
    diagonalMap c (rename (fun j => (o,j))
      (MvPolynomial.map f (HallLittlewoodIntegralBasisInputR3.polynomial h μ))) =
        c o ^ d • rename (fun j => (o,j))
          (MvPolynomial.map f (HallLittlewoodIntegralBasisInputR3.polynomial h μ)) :=
  diagonalMap_rename_homogeneous c o _
    ((HallLittlewoodIntegralBasisInputR3.polynomial_homogeneous h μ).map f)
end Diagonal

section Basis
variable {O R : Type*} [Fintype O] [DecidableEq O] [CommRing R]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (f : ℚ →+* R) (w : O → ℕ) (n N : ℕ) (hw : ∀ o, 0 < w o)
  (Q : ℚ) (hQ : Q ≠ 0) (c : O → R)

def scaleWeight (i : Index w n N) : R := ∏ o, c o ^ (i.1.val o).val

omit [DecidableEq O] in
theorem scaleWeight_labels (i : Index w n N) :
    scaleWeight w n N c i = ∏ o, c o ^ (labels w n N i o).card := by
  simp only [scaleWeight, labels, PartitionShapeEquivalenceR3.diagram_card]

theorem diagonalMap_normalizedBasis (i : Index w n N) :
    diagonalMap c (normalizedBasis h hb f w n N hw Q hQ i).val =
      scaleWeight w n N c i • (normalizedBasis h hb f w n N hw Q hQ i).val := by
  rw [normalizedBasis_val, map_smul, map_prod]
  simp_rw [diagonalMap_hallLittlewood]
  rw [Finset.prod_smul]
  simp only [smul_smul]
  change (_ * scaleWeight w n N c i) • _ = (scaleWeight w n N c i * _) • _
  rw [mul_comm]

/-- Expansion is used to prove preservation of the actual subspace. -/
theorem diagonalMap_expansion (p : space R w n N) :
    diagonalMap c p.val =
      (∑ i : Index w n N,
        ((normalizedBasis h hb f w n N hw Q hQ).repr p i * scaleWeight w n N c i) •
          normalizedBasis h hb f w n N hw Q hQ i : space R w n N).val := by
  have he := congrArg (fun p : space R w n N => diagonalMap c p.val)
    ((normalizedBasis h hb f w n N hw Q hQ).sum_repr p)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
    diagonalMap_normalizedBasis, smul_smul] using he.symm

include h hb f hw Q hQ in
theorem diagonalMap_mem (p : space R w n N) :
    diagonalMap c p.val ∈ space R w n N := by
  rw [diagonalMap_expansion h hb f w n N hw Q hQ c p]
  exact (∑ i : Index w n N,
    ((normalizedBasis h hb f w n N hw Q hQ).repr p i * scaleWeight w n N c i) •
      normalizedBasis h hb f w n N hw Q hQ i : space R w n N).property

/-- The literal substitution, now on the proved weighted symmetric subspace. -/
def scale : space R w n N →ₗ[R] space R w n N where
  toFun p := ⟨diagonalMap c p.val, diagonalMap_mem h hb f w n N hw Q hQ c p⟩
  map_add' p q := by apply Subtype.ext; exact map_add (diagonalMap c) p.val q.val
  map_smul' a p := by apply Subtype.ext; exact map_smul (diagonalMap c) a p.val

@[simp] theorem scale_val (p : space R w n N) :
    (scale h hb f w n N hw Q hQ c p).val = diagonalMap c p.val := rfl

theorem scale_expansion (p : space R w n N) :
    scale h hb f w n N hw Q hQ c p =
      ∑ i : Index w n N,
        ((normalizedBasis h hb f w n N hw Q hQ).repr p i * scaleWeight w n N c i) •
          normalizedBasis h hb f w n N hw Q hQ i := by
  apply Subtype.ext
  exact diagonalMap_expansion h hb f w n N hw Q hQ c p

theorem coefficients_scale (p : space R w n N) (i : Index w n N) :
    (normalizedBasis h hb f w n N hw Q hQ).repr (scale h hb f w n N hw Q hQ c p) i =
      (normalizedBasis h hb f w n N hw Q hQ).repr p i * scaleWeight w n N c i := by
  rw [scale_expansion]
  exact congrFun ((normalizedBasis h hb f w n N hw Q hQ).repr_sum_self _) i
end Basis

end Feit.MultialphabetDiagonalScalingR5
