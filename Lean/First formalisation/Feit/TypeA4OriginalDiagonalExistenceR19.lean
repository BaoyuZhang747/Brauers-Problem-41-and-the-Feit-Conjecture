import Feit.TypeA4OriginalDiagonalCorrectionR19

/-! The registered type-A inputs choose one rational decomposition. The
original global tensor action then supplies a rational fourth-period correction
on each actual diagonal component of that same decomposition. -/
noncomputable section
open scoped TensorProduct
namespace Feit.TypeA4OriginalDiagonalExistenceR19
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2 HeckeAbsoluteSimpleInputR2
open TypeA4SplitFactorCorrectionR19 TypeA4LongestWordUnitR13
open TypeA4SelectedComponentCorrectionR19 TypeA4OriginalDiagonalCorrectionR19
open RationalHeckeCornerR2 MatrixComponentRangeR14

variable (hBasis : TypeABasisInput.{0}) (hAbsolute : TypeAAbsoluteSimpleInput.{0,0})
  (r : ℚ) (hr : r ≠ 0)
  {K G V : Type*} [Field K] [CharZero K] [Group G] [AddCommGroup V] [Module K V]
  (rho : Representation K G V)
  (alpha : K ⊗[ℚ] (TypeA ℚ 5 (r ^ 2) ⊗[ℚ] TypeA ℚ 5 (r ^ 2)) ≃ₐ[K]
    Representation.IntertwiningMap rho rho)
  (D : (Module.End K V)ˣ)

local notation "R" => deltaUnit (r ^ 2) (pow_ne_zero 2 hr)

include hBasis hAbsolute in
theorem exists_original_diagonal_corrections
    (hact : ∀ a b : TypeA ℚ 5 (r ^ 2),
      D.val * (SourceHeckeCornerR2.image rho alpha (a ⊗ₜ[ℚ] b)).toLinearMap * D.inv =
        (SourceHeckeCornerR2.image rho alpha
          (b ⊗ₜ[ℚ] ((R).val * a * (R).inv))).toLinearMap) :
    ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
      ∃ eA : TypeA ℚ 5 (r ^ 2) ≃ₐ[ℚ]
          ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℚ,
        let n := fun i => Fin (d i)
        let pn := fun p : Fin m × Fin m => n p.1 × n p.2
        let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
        let Phi := matrixDecomposition pn ET rho alpha
        ∀ i, ∃ B : (Matrix (pn (i, i)) (pn (i, i)) K)ˣ,
          ∃ b : Matrix (pn (i, i)) (pn (i, i)) ℚ,
            B.val = b.map (algebraMap ℚ K) ∧ B ^ 4 = 1 ∧
            ∀ N : Matrix (pn (i, i)) (pn (i, i)) K,
              D.val * (component pn rho Phi (i, i) N).toLinearMap * D.inv =
                (component pn rho Phi (i, i) (B.val * N * B.inv)).toLinearMap := by
  obtain ⟨m, d, hd, eA, _⟩ := exists_split_tensor_corrections hBasis hAbsolute r hr
  refine ⟨m, d, hd, eA, ?_⟩
  intro n₀ pn₀ ET₀ Phi₀
  intro i
  letI : NeZero (d i) := hd i
  let n : Fin m → Type := fun j => Fin (d j)
  let rhoA := factor n r eA i
  have hsurj : Function.Surjective rhoA := factor_surjective n r eA i
  let e : Matrix (n i) (n i) ℚ ≃ₐ[ℚ] Matrix (n i) (n i) ℚ := AlgEquiv.refl
  let MT := SplitMatrixTensorR2.matrixTensor ℚ (n i) (n i)
  let B := matrixUnit hBasis hAbsolute r hr rhoA hsurj e (K := K) MT
  let b := MT (TypeA4SplitTensorCorrectionR14.correctionUnit
    hBasis hAbsolute r hr rhoA hsurj e).val
  refine ⟨B, b, ?_, ?_, ?_⟩
  · exact matrixUnit_rational hBasis hAbsolute r hr rhoA hsurj e MT
  · exact matrixUnit_pow_four hBasis hAbsolute r hr rhoA hsurj e MT
  · intro N
    exact original_diagonal_innerness n r hr eA hBasis hAbsolute rho alpha D hact i N

end Feit.TypeA4OriginalDiagonalExistenceR19
