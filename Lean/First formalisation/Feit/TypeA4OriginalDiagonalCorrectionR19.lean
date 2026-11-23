import Feit.TypeA4SplitFactorCorrectionR19
import Feit.TypeA4SelectedComponentCorrectionR19
import Feit.TensorPairComponentActionR19

/-! The actual global tensor action supplies the normalized diagonal action
and full K-component innerness for the existing rational correction. The factor
map and normalized unit refer to the same eA; no new local action is assumed. -/
noncomputable section
open scoped TensorProduct
namespace Feit.TypeA4OriginalDiagonalCorrectionR19
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2 HeckeAbsoluteSimpleInputR2
open TypeA4SplitFactorCorrectionR19 TypeA4LongestWordUnitR13
open TypeA4SelectedComponentCorrectionR19 RationalHeckeCornerR2 MatrixComponentRangeR14

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (n : ι → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (r : ℚ) (hr : r ≠ 0)
  (eA : TypeA ℚ 5 (r ^ 2) ≃ₐ[ℚ] ∀ i, Matrix (n i) (n i) ℚ)
  (hBasis : TypeABasisInput.{0}) (hAbsolute : TypeAAbsoluteSimpleInput.{0,0})
  {K G V : Type*} [Field K] [CharZero K] [Group G] [AddCommGroup V] [Module K V]
  (rho : Representation K G V)
  (alpha : K ⊗[ℚ] (TypeA ℚ 5 (r ^ 2) ⊗[ℚ] TypeA ℚ 5 (r ^ 2)) ≃ₐ[K]
    Representation.IntertwiningMap rho rho)
  (D : (Module.End K V)ˣ)

local notation "R" => deltaUnit (r ^ 2) (pow_ne_zero 2 hr)
local notation "pn" => (fun p : ι × ι => n (Prod.fst p) × n (Prod.snd p))
local notation "ET" => SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
local notation "Phi" => matrixDecomposition pn (ET) rho alpha

variable (hact : ∀ a b : TypeA ℚ 5 (r ^ 2),
    D.val * (SourceHeckeCornerR2.image rho alpha (a ⊗ₜ[ℚ] b)).toLinearMap * D.inv =
      (SourceHeckeCornerR2.image rho alpha (b ⊗ₜ[ℚ]
        ((deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).val * a *
          (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).inv))).toLinearMap)
  (i : ι) [Nonempty (n i)]

local notation "MT" => SplitMatrixTensorR2.matrixTensor ℚ (n i) (n i)
local notation "U" => TypeA4SplitTensorCorrectionR14.unit hBasis hAbsolute r hr
  (factor n r eA i) (factor_surjective n r eA i) (AlgEquiv.refl : Matrix (n i) (n i) ℚ ≃ₐ[ℚ] Matrix (n i) (n i) ℚ)
local notation "B" => matrixUnit hBasis hAbsolute r hr
  (factor n r eA i) (factor_surjective n r eA i)
  (AlgEquiv.refl : Matrix (n i) (n i) ℚ ≃ₐ[ℚ] Matrix (n i) (n i) ℚ) (K := K) (MT)

include hact in
theorem original_diagonal_action (x y : Matrix (n i) (n i) ℚ) :
    D.val * (component pn rho (Phi) (i, i)
      (rationalEmbedding (K := K) (MT) (x ⊗ₜ[ℚ] y))).toLinearMap * D.inv =
    (component pn rho (Phi) (i, i)
      (rationalEmbedding (K := K) (MT)
        (y ⊗ₜ[ℚ] ((U).val * x * ((U)⁻¹).val)))).toLinearMap := by
  rw [rationalEmbedding_apply, rationalEmbedding_apply,
    unit_conjugation_factor n r eA hBasis hAbsolute hr i x]
  exact TensorPairComponentActionR19.diagonal_component_action
    n eA rho alpha D (R) hact i x y

include hact in
theorem original_diagonal_innerness (N : Matrix (n i × n i) (n i × n i) K) :
    D.val * (component pn rho (Phi) (i, i) N).toLinearMap * D.inv =
      (component pn rho (Phi) (i, i) ((B).val * N * (B).inv)).toLinearMap := by
  let op : Matrix (n i × n i) (n i × n i) K →ₗ[K] Module.End K V :=
    (Representation.IntertwiningMap.toLinearMapl rho rho).comp
      ((Phi).toLinearMap.comp
        (LinearMap.single K (fun p : ι × ι => Matrix (pn p) (pn p) K) (i, i)))
  let B₀ : (Matrix (n i × n i) (n i × n i) K)ˣ := (B)
  let L : Matrix (n i × n i) (n i × n i) K →ₗ[K] Module.End K V :=
    { toFun := fun M => D.val * op M * D.inv
      map_add' := by intro M P; simp only [map_add, mul_add, add_mul]
      map_smul' := by
        intro a M
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  let F : Matrix (n i × n i) (n i × n i) K →ₗ[K] Module.End K V :=
    { toFun := fun M => op (B₀.val * M * B₀.inv)
      map_add' := by intro M P; simp only [map_add, mul_add, add_mul]
      map_smul' := by
        intro a M
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  have ht (z : Matrix (n i) (n i) ℚ ⊗[ℚ] Matrix (n i) (n i) ℚ) :
      L (rationalEmbedding (K := K) (MT) z) =
        F (rationalEmbedding (K := K) (MT) z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      have hb :
          B₀.val * rationalEmbedding (K := K) (MT) (x ⊗ₜ[ℚ] y) * B₀.inv =
            rationalEmbedding (K := K) (MT)
              (y ⊗ₜ[ℚ] ((U).val * x * ((U)⁻¹).val)) := by
        change rationalEmbedding (MT)
            (TypeA4SplitTensorCorrectionR14.correctionUnit hBasis hAbsolute r hr
              (factor n r eA i) (factor_surjective n r eA i)
              (AlgEquiv.refl : Matrix (n i) (n i) ℚ ≃ₐ[ℚ] Matrix (n i) (n i) ℚ)).val *
          rationalEmbedding (MT) (x ⊗ₜ[ℚ] y) *
          rationalEmbedding (MT)
            ((TypeA4SplitTensorCorrectionR14.correctionUnit hBasis hAbsolute r hr
              (factor n r eA i) (factor_surjective n r eA i)
              (AlgEquiv.refl : Matrix (n i) (n i) ℚ ≃ₐ[ℚ] Matrix (n i) (n i) ℚ))⁻¹).val = _
        rw [← map_mul, ← map_mul, TypeA4SplitTensorCorrectionR14.correctionUnit_conjugate]
      change D.val * op (rationalEmbedding (MT) (x ⊗ₜ[ℚ] y)) * D.inv =
        op (B₀.val * rationalEmbedding (MT) (x ⊗ₜ[ℚ] y) * B₀.inv)
      rw [hb]
      exact original_diagonal_action n r hr eA hBasis hAbsolute rho alpha D hact i x y
    | add z w hz hw => simp only [map_add, hz, hw]
  have hq (M : Matrix (n i × n i) (n i × n i) ℚ) :
      L (M.map (algebraMap ℚ K)) = F (M.map (algebraMap ℚ K)) := by
    simpa only [rationalEmbedding_apply, AlgEquiv.apply_symm_apply] using ht ((MT).symm M)
  obtain ⟨z, rfl⟩ :=
    (RationalMatrixBaseChangeR2.matrixScalarEquiv K (n i × n i)).surjective N
  change L (RationalMatrixBaseChangeR2.matrixScalarEquiv K (n i × n i) z) =
    F (RationalMatrixBaseChangeR2.matrixScalarEquiv K (n i × n i) z)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a M =>
    rw [RationalMatrixBaseChangeR2.matrixScalarEquiv_tmul, map_smul, map_smul, hq]
  | add z w hz hw => simp only [map_add, hz, hw]

end Feit.TypeA4OriginalDiagonalCorrectionR19
