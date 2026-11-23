import Feit.CarterGammaLongestClosureScalarR27
import Feit.CarterGammaLongestWeightedDeterminantR26
import Feit.QuadraticMatrixDeterminantR13
import Mathlib.LinearAlgebra.Dimension.Finite

/-! The same nonzero simple action of a split algebra has a finite column
basis. Its actual quadratic matrices determine bounded determinant counts,
and a central word square gives the scalar power in that same basis. -/
noncomputable section
open scoped Matrix
namespace Feit.SplitSimpleQuadraticDeterminantR27
open CoxeterHeckePresentationR2 MatrixProductSimpleActionR27
open StandardMatrixProductCornerR2

/-- Reflect the actual characteristic-root determinant through the field
embedding. Distinct roots and a nonzero parameter are unnecessary. -/
theorem det_eq_of_quadratic_field {K I : Type*} [Field K]
    [Fintype I] [DecidableEq I] (M : Matrix I I K) (q : K)
    (hM : (M - q • 1) * (M + 1) = 0) :
    ∃ c ≤ Fintype.card I, M.det = (-1 : K) ^ (Fintype.card I - c) * q ^ c := by
  let f : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  let F : Matrix I I K →+* Matrix I I (AlgebraicClosure K) := f.mapMatrix
  have hs : F (q • 1) = f q • (1 : Matrix I I (AlgebraicClosure K)) := by
    change (q • (1 : Matrix I I K)).map f = f q • 1
    ext i j
    by_cases hij : i = j <;>
      simp [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hij]
  have hF : (F M - f q • 1) * (F M + 1) = 0 := by
    simpa only [map_mul, map_sub, map_add, map_one, map_zero, hs] using congrArg F hM
  obtain ⟨c, hc, hd⟩ := QuadraticMatrixDeterminantR13.det_eq_of_quadratic (F M) (f q) hF
  refine ⟨c, hc, ?_⟩
  apply f.injective
  simpa only [map_mul, map_pow, map_neg, map_one] using (f.map_det M).trans hd

variable {K H V T : Type*} [Field K] [Ring H] [_root_.Algebra K H]
  [AddCommGroup V] [Module K V] [Nontrivial V]
  {r : ℕ} (dim : Fin r → ℕ)

/-- The splitting is an intermediate input; the original consumer constructs
it once. The basis, bounded counts and scalar are all derived here. -/
theorem exists_basis_scalar_determinant
    (Phi : H ≃ₐ[K] Π i, Matrix (Fin (dim i)) (Fin (dim i)) K)
    (alpha : H →ₐ[K] Module.End K V) (halpha : IsSimpleAction alpha)
    (g : T → H) (x : K) (a : T → ℕ)
    (hquad : ∀ j, (g j - (x ^ a j) • 1) * (g j + 1) = 0)
    (l : List T) (hcentral : ∀ y : H, word g l ^ 2 * y = y * word g l ^ 2) :
    ∃ (i : Fin r) (e : (Fin (dim i) → K) ≃ₗ[K] V),
      (∀ y u, e (Phi y i *ᵥ u) = alpha y (e u)) ∧
      let b := (Pi.basisFun K (Fin (dim i))).map e
      ∃ (c : T → ℕ) (z : K),
        0 < dim i ∧ dim i = Module.finrank K V ∧
        (∀ j, c j ≤ dim i) ∧
        (∀ j, (LinearMap.toMatrix b b (alpha (g j))).det =
          (-1 : K) ^ (dim i - c j) * (x ^ a j) ^ c j) ∧
        alpha (word g l ^ 2) = z • 1 ∧
        (∀ z', alpha (word g l ^ 2) = z' • 1 → z' = z) ∧
        z ^ dim i = x ^ (2 * (l.map (fun j => a j * c j)).sum) := by
  classical
  let beta : MatrixProduct (K := K) (fun i : Fin r => Fin (dim i)) →ₐ[K]
      Module.End K V := alpha.comp Phi.symm.toAlgHom
  have hbeta : IsSimpleAction beta := by
    intro Q hQ
    apply halpha Q
    intro y v hv
    simpa only [beta, AlgHom.comp_apply, AlgEquiv.coe_algHom, Phi.symm_apply_apply] using
      hQ (Phi y) v hv
  obtain ⟨i, e, he⟩ := exists_column_equivalence (fun i : Fin r => Fin (dim i)) beta hbeta
  have he' (y : H) (u : Fin (dim i) → K) : e (Phi y i *ᵥ u) = alpha y (e u) := by
    simpa only [beta, AlgHom.comp_apply, AlgEquiv.coe_algHom, Phi.symm_apply_apply] using he (Phi y) u
  let b := (Pi.basisFun K (Fin (dim i))).map e
  letI : Module.Finite K V := Module.Finite.of_basis b
  have hn : dim i = Module.finrank K V := by
    simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis b).symm
  have hpos : 0 < dim i := hn.symm ▸ Module.finrank_pos (R := K) (M := V)
  have hcentral' : ∀ y, Phi (word g l ^ 2) * y = y * Phi (word g l ^ 2) := by
    intro y
    have h := congrArg Phi (hcentral (Phi.symm y))
    simpa only [map_mul, Phi.apply_symm_apply] using h
  have hscalar : ∃! z : K, alpha (word g l ^ 2) = z • 1 := by
    have h := CarterGammaLongestClosureScalarR27.scalar_of_central_product_action
      (fun i : Fin r => Fin (dim i)) beta hbeta (Phi (word g l ^ 2)) hcentral'
    simpa only [beta, AlgHom.comp_apply, AlgEquiv.coe_algHom, Phi.symm_apply_apply] using h
  obtain ⟨z, hz, huniq⟩ := hscalar
  let D : H →ₐ[K] Matrix (Fin (dim i)) (Fin (dim i)) K :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp alpha
  have hquadD (j : T) : (D (g j) - (x ^ a j) • 1) * (D (g j) + 1) = 0 := by
    simpa only [map_mul, map_sub, map_smul, map_one, map_add, map_zero] using congrArg D (hquad j)
  have hcount (j : T) : ∃ c ≤ dim i,
      (D (g j)).det = (-1 : K) ^ (dim i - c) * (x ^ a j) ^ c := by
    simpa only [Fintype.card_fin] using det_eq_of_quadratic_field (D (g j)) (x ^ a j) (hquadD j)
  choose c hc hd using hcount
  have hDz : D (word g l ^ 2) = z • 1 := by
    change LinearMap.toMatrix b b (alpha (word g l ^ 2)) = z • 1
    rw [hz, map_smul, LinearMap.toMatrix_one]
  refine ⟨i, e, he', c, z, hpos, hn, hc, hd, hz, huniq, ?_⟩
  calc
    z ^ dim i = (z • (1 : Matrix (Fin (dim i)) (Fin (dim i)) K)).det := by
      simp only [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    _ = (D (word g l ^ 2)).det := congrArg Matrix.det hDz.symm
    _ = (D (word g l)).det ^ 2 := by rw [map_pow, Matrix.det_pow]
    _ = _ := CarterGammaLongestWeightedDeterminantR26.det_word_sq
      (dim i) D.toMonoidHom g x a c hd l

end Feit.SplitSimpleQuadraticDeterminantR27
