import Feit.MatrixComponentRangeR14
import Feit.SourceHeckeCornerR2

/-! Identify the selected whole-component range with the original rational
central projector. The full local commutant action is constructed from the
original splitting and alpha, with no independent local model. -/

noncomputable section
namespace Feit.SourceHeckeComponentRangeR14

open TensorProduct StandardMatrixProductCornerR2 RationalMatrixBaseChangeR2
open RationalHeckeCornerR2 SourceHeckeCornerR2 MatrixComponentRangeR14

variable {K A G V ι : Type*} [Field K] [CharZero K]
  [Ring A] [Algebra ℚ A] [Group G] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap ρ ρ) (i : ι)

/-- The original rational element supported on the selected component. -/
def rationalComponent (M : Matrix (n i) (n i) ℚ) : A := eA.symm (Pi.single i M)

/-- The original rational action and the derived component operator coincide. -/
theorem component_eq_image (M : Matrix (n i) (n i) ℚ) :
    component n ρ (matrixDecomposition n eA ρ α) i (M.map (algebraMap ℚ K)) =
      image ρ α (rationalComponent n eA i M) := by
  change α ((splitBaseChange K n eA).symm (Pi.single i (M.map (algebraMap ℚ K)))) =
    α (1 ⊗ₜ[ℚ] rationalComponent n eA i M)
  apply congrArg α
  apply (splitBaseChange K n eA).injective
  rw [AlgEquiv.apply_symm_apply]
  funext j
  rw [splitBaseChange_tmul, one_smul]
  change (Pi.single i (M.map (algebraMap ℚ K)) : MatrixProduct (K := K) n) j =
    (eA (eA.symm (Pi.single i M)) j).map (algebraMap ℚ K)
  rw [eA.apply_symm_apply]
  by_cases h : j = i
  · subst j; simp
  · simp [h, Ne.symm h]

/-- In particular the whole-block identity is the original central projector. -/
theorem component_one_eq_image :
    component n ρ (matrixDecomposition n eA ρ α) i 1 =
      image ρ α (rationalComponent n eA i 1) := by
  simpa using component_eq_image n eA ρ α i (1 : Matrix (n i) (n i) ℚ)

/-- The selected rational factor is the full local commutant after extension. -/
def componentAction : K ⊗[ℚ] Matrix (n i) (n i) ℚ ≃ₐ[K]
    Representation.IntertwiningMap
      (component n ρ (matrixDecomposition n eA ρ α) i 1).range.toRepresentation
      (component n ρ (matrixDecomposition n eA ρ α) i 1).range.toRepresentation :=
  (matrixScalarEquiv K (n i)).trans (blockAction n ρ (matrixDecomposition n eA ρ α) i)

theorem componentAction_tmul (a : K) (M : Matrix (n i) (n i) ℚ) :
    componentAction n eA ρ α i (a ⊗ₜ[ℚ] M) =
      a • blockAction n ρ (matrixDecomposition n eA ρ α) i (M.map (algebraMap ℚ K)) := by
  change blockAction n ρ (matrixDecomposition n eA ρ α) i
    (matrixScalarEquiv K (n i) (a ⊗ₜ[ℚ] M)) = _
  rw [matrixScalarEquiv_tmul]
  exact (blockAction n ρ (matrixDecomposition n eA ρ α) i).toLinearEquiv.map_smul a _

/-- Every rational local operator acts by the SAME original rational element. -/
theorem componentAction_apply (M : Matrix (n i) (n i) ℚ)
    (x : LinearMap.range (component n ρ (matrixDecomposition n eA ρ α) i 1).toLinearMap) :
    (componentAction n eA ρ α i (1 ⊗ₜ[ℚ] M) x : V) =
      image ρ α (rationalComponent n eA i M) (x : V) := by
  rw [componentAction_tmul, one_smul]
  exact (blockAction_apply n ρ (matrixDecomposition n eA ρ α) i
    (M.map (algebraMap ℚ K)) x).trans
      (congrArg (fun t : Representation.IntertwiningMap ρ ρ => t (x : V))
        (component_eq_image n eA ρ α i M))

end Feit.SourceHeckeComponentRangeR14
