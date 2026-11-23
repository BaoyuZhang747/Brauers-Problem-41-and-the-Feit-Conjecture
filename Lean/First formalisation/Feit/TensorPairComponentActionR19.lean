import Feit.TensorPairProjectorDiagonalR19

/-! The supported rational matrix in an actual pair component is the tensor
of the two supported one-factor matrices. Consequently the original pure-tensor
swap action supplies the full rational diagonal-component action, not just its
central projector. The one-factor conjugating matrix remains the literal image
of the original unit. -/
noncomputable section
open scoped TensorProduct Kronecker
namespace Feit.TensorPairComponentActionR19
open TensorProduct SourceHeckeComponentRangeR14 SourceHeckeCornerR2
open RationalHeckeCornerR2 MatrixComponentRangeR14

variable {H ι : Type*} [Ring H] [Algebra ℚ H] [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : H ≃ₐ[ℚ] ∀ i, Matrix (n i) (n i) ℚ)

local notation "pn" => (fun p : ι × ι => n (Prod.fst p) × n (Prod.snd p))
local notation "ET" => SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA

theorem pair_component (i j : ι) (x : Matrix (n i) (n i) ℚ)
    (y : Matrix (n j) (n j) ℚ) :
    rationalComponent pn (ET) (i, j)
        (SplitMatrixTensorR2.matrixTensor ℚ (n i) (n j) (x ⊗ₜ[ℚ] y)) =
      rationalComponent n eA i x ⊗ₜ[ℚ] rationalComponent n eA j y := by
  apply (ET).injective
  change (ET) ((ET).symm (Pi.single (i, j) _)) = _
  rw [AlgEquiv.apply_symm_apply]
  funext p
  rw [SplitMatrixTensorR2.tensorOfDecompositions_tmul]
  simp only [rationalComponent, AlgEquiv.apply_symm_apply]
  obtain ⟨s, t⟩ := p
  by_cases hs : s = i
  · subst s
    by_cases ht : t = j
    · subst t
      simp only [Pi.single_eq_same, SplitMatrixTensorR2.matrixTensor_tmul]
    · simp [ht, Ne.symm ht, Matrix.kronecker_zero]
  · simp [hs, Ne.symm hs, Matrix.zero_kronecker]

theorem mul_supported (a b : H) (i : ι) (x : Matrix (n i) (n i) ℚ) :
    a * rationalComponent n eA i x * b =
      rationalComponent n eA i (eA a i * x * eA b i) := by
  apply eA.injective
  simp only [map_mul, rationalComponent, AlgEquiv.apply_symm_apply]
  funext j
  simp only [Pi.mul_apply]
  by_cases h : j = i
  · subst j
    simp
  · simp [h, Ne.symm h]

variable {K G V : Type*} [Field K] [CharZero K] [Group G]
  [AddCommGroup V] [Module K V] (ρ : Representation K G V)
  (α : K ⊗[ℚ] (H ⊗[ℚ] H) ≃ₐ[K] Representation.IntertwiningMap ρ ρ)

local notation "Φ" => matrixDecomposition pn (ET) ρ α

theorem diagonal_component_action (D : (Module.End K V)ˣ) (R : Hˣ)
    (hact : ∀ a b : H,
      D.val * (image ρ α (a ⊗ₜ[ℚ] b)).toLinearMap * D.inv =
        (image ρ α (b ⊗ₜ[ℚ] (R.val * a * R.inv))).toLinearMap)
    (i : ι) (x y : Matrix (n i) (n i) ℚ) :
    D.val * (component pn ρ (Φ) (i, i)
      ((SplitMatrixTensorR2.matrixTensor ℚ (n i) (n i)
        (x ⊗ₜ[ℚ] y)).map (algebraMap ℚ K))).toLinearMap * D.inv =
      (component pn ρ (Φ) (i, i)
        ((SplitMatrixTensorR2.matrixTensor ℚ (n i) (n i)
          (y ⊗ₜ[ℚ] (eA R.val i * x * eA R.inv i))).map
            (algebraMap ℚ K))).toLinearMap := by
  rw [component_eq_image pn (ET) ρ α (i, i),
    component_eq_image pn (ET) ρ α (i, i),
    pair_component n eA i i, pair_component n eA i i]
  rw [hact, mul_supported]

end Feit.TensorPairComponentActionR19
