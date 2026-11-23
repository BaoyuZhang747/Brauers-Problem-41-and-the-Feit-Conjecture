import Feit.RationalA4TensorActionR19
import Feit.TensorPairProjectorDiagonalR19

/-! Changing the rational presentation preserves the literal primitive and
whole-block operators. Thus inertia of the original matrix block can be used
in the tensor presentation without choosing another splitting or index. -/
noncomputable section
open scoped TensorProduct
namespace Feit.RationalTensorDecompositionTransportR20
open TensorProduct StandardMatrixProductCornerR2 RationalMatrixBaseChangeR2
open RationalHeckeCornerR2 SourceHeckeComponentRangeR14 MatrixComponentRangeR14

variable {K A B G V ι : Type*} [Field K] [CharZero K]
  [Semiring A] [Algebra ℚ A] [Semiring B] [Algebra ℚ B]
  [Group G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (e : A ≃ₐ[ℚ] B) (eB : B ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (rho : Representation K G V)
  (alpha : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap rho rho)

theorem rationalImage_trans (i : ι) (j : n i) :
    rationalImage n (e.trans eB) rho alpha i j =
      rationalImage n eB rho
        ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e.symm).trans alpha)
        i j := by
  rfl

theorem matrixDecomposition_trans :
    matrixDecomposition n (e.trans eB) rho alpha =
      matrixDecomposition n eB rho
        ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e.symm).trans alpha) := by
  apply AlgEquiv.ext
  intro x
  change alpha ((splitBaseChange K n (e.trans eB)).symm x) =
    alpha ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e.symm)
      ((splitBaseChange K n eB).symm x))
  apply congrArg alpha
  apply (splitBaseChange K n (e.trans eB)).injective
  rw [AlgEquiv.apply_symm_apply]
  have he (z : K ⊗[ℚ] B) :
      splitBaseChange K n (e.trans eB)
        ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e.symm) z) =
      splitBaseChange K n eB z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      funext i
      change a • (eB (e (e.symm b)) i).map (algebraMap ℚ K) =
        a • (eB b i).map (algebraMap ℚ K)
      rw [e.apply_symm_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [he, AlgEquiv.apply_symm_apply]

theorem component_one_trans (i : ι) :
    component n rho (matrixDecomposition n (e.trans eB) rho alpha) i 1 =
      component n rho (matrixDecomposition n eB rho
        ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e.symm).trans alpha))
        i 1 := by
  rw [matrixDecomposition_trans]

theorem diagonal_of_original_component_fixed
    (s : ℚ) (hs : s ≠ 0)
    (eH : A ≃ₐ[ℚ]
      (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
        CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2)))
    (eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
      MatrixProduct (K := ℚ) n)
    (D : (Module.End K V)ˣ)
    (hact : RationalA4TensorActionR19.Holds s hs rho
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alpha) D)
    (i j : ι) (xi : n i) (xj : n j)
    (hfixed : Commute D.val
      (component (fun k : ι × ι => n k.1 × n k.2) rho
        (matrixDecomposition (fun k : ι × ι => n k.1 × n k.2)
          (eH.trans (SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA))
          rho alpha) (i, j) 1).toLinearMap) :
    i = j := by
  rw [component_one_trans] at hfixed
  exact TensorPairProjectorDiagonalR19.diagonal_of_component_fixed n eA rho
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alpha)
    D (TypeA4LongestWordUnitR13.deltaUnit (s ^ 2) (pow_ne_zero 2 hs))
    (fun a b => hact a b) i j xi xj hfixed

end Feit.RationalTensorDecompositionTransportR20
