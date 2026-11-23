import Feit.SplitMatrixTensorR2
import Feit.SourceHeckeComponentRangeR14

/-! The actual tensor decomposition labels components by pairs. The original
rational central projector is a pure tensor of the two coordinate projectors.
An actual swap/opposition action exchanges its labels; stability of that SAME
nonzero component forces the labels to agree. No universal diagonal assertion
or correction unit is introduced. -/
noncomputable section
open scoped TensorProduct Kronecker
namespace Feit.TensorPairProjectorDiagonalR19
open TensorProduct SourceHeckeComponentRangeR14 SourceHeckeCornerR2
open RationalHeckeCornerR2 MatrixComponentRangeR14

variable {H ι : Type*} [Ring H] [Algebra ℚ H] [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : H ≃ₐ[ℚ] ∀ i, Matrix (n i) (n i) ℚ)

local notation "pn" => (fun p : ι × ι => n (Prod.fst p) × n (Prod.snd p))
local notation "ET" => SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA

def centralProjector (i : ι) : H := eA.symm (Pi.single i 1)

theorem centralProjector_conjugate (R : Hˣ) (i : ι) :
    R.val * centralProjector n eA i * R.inv = centralProjector n eA i := by
  apply eA.injective
  simp only [map_mul, centralProjector, AlgEquiv.apply_symm_apply]
  funext j
  simp only [Pi.mul_apply]
  by_cases h : j = i
  · subst j
    simp only [Pi.single_eq_same, mul_one]
    have hR := congrArg (fun x : H => eA x i) R.val_inv
    simpa only [map_mul, map_one, Pi.mul_apply, Pi.one_apply] using hR
  · simp [h, Ne.symm h]

/-- The original rational component identity is the actual tensor projector. -/
theorem pair_projector (i j : ι) :
    rationalComponent pn (ET) (i, j) 1 =
      centralProjector n eA i ⊗ₜ[ℚ] centralProjector n eA j := by
  apply (ET).injective
  change (ET) ((ET).symm (Pi.single (i, j) 1)) = _
  rw [AlgEquiv.apply_symm_apply]
  funext p
  rw [SplitMatrixTensorR2.tensorOfDecompositions_tmul]
  simp only [centralProjector, AlgEquiv.apply_symm_apply]
  obtain ⟨s, t⟩ := p
  by_cases hs : s = i
  · subst s
    by_cases ht : t = j
    · subst t
      simp [Matrix.one_kronecker_one]
    · simp [ht, Ne.symm ht, Matrix.kronecker_zero]
  · simp [hs, Ne.symm hs, Matrix.zero_kronecker]

theorem pair_projector_swap (R : Hˣ) (θ : H ⊗[ℚ] H →ₐ[ℚ] H ⊗[ℚ] H)
    (hθ : ∀ x y : H, θ (x ⊗ₜ[ℚ] y) = y ⊗ₜ[ℚ] (R.val * x * R.inv))
    (i j : ι) :
    θ (rationalComponent pn (ET) (i, j) 1) =
      rationalComponent pn (ET) (j, i) 1 := by
  rw [pair_projector, pair_projector, hθ, centralProjector_conjugate]

variable {K G V : Type*} [Field K] [CharZero K] [Group G]
  [AddCommGroup V] [Module K V] (ρ : Representation K G V)
  (α : K ⊗[ℚ] (H ⊗[ℚ] H) ≃ₐ[K] Representation.IntertwiningMap ρ ρ)

local notation "Φ" => matrixDecomposition pn (ET) ρ α

/-- Nonzero is witnessed on a literal original matrix coordinate. -/
theorem component_one_ne_zero (i j : ι) (xi : n i) (xj : n j) :
    component pn ρ (Φ) (i, j) 1 ≠ 0 := by
  intro hz
  have hsingle : (Pi.single (i, j) 1 : ∀ p : ι × ι, Matrix (pn p) (pn p) K) = 0 :=
    by
      generalize (Φ) = φ at hz
      exact φ.injective (hz.trans (map_zero φ).symm)
  have hv := congrArg (fun z : ∀ p, Matrix (pn p) (pn p) K =>
    z (i, j) (xi, xj) (xi, xj)) hsingle
  simpa using hv

/-- The original operator action sends the selected projector to the swapped one. -/
theorem original_component_swapped (D : (Module.End K V)ˣ) (R : Hˣ)
    (hact : ∀ x y : H,
      D.val * (image ρ α (x ⊗ₜ[ℚ] y)).toLinearMap * D.inv =
        (image ρ α (y ⊗ₜ[ℚ] (R.val * x * R.inv))).toLinearMap)
    (i j : ι) :
    D.val * (component pn ρ (Φ) (i, j) 1).toLinearMap * D.inv =
      (component pn ρ (Φ) (j, i) 1).toLinearMap := by
  rw [component_one_eq_image pn (ET) ρ α (i, j),
    component_one_eq_image pn (ET) ρ α (j, i),
    pair_projector n eA i j, pair_projector n eA j i]
  rw [hact, centralProjector_conjugate]

/-- Stability of the same original nonzero block forces a diagonal factor. -/
theorem diagonal_of_component_fixed (D : (Module.End K V)ˣ) (R : Hˣ)
    (hact : ∀ x y : H,
      D.val * (image ρ α (x ⊗ₜ[ℚ] y)).toLinearMap * D.inv =
        (image ρ α (y ⊗ₜ[ℚ] (R.val * x * R.inv))).toLinearMap)
    (i j : ι) (xi : n i) (xj : n j)
    (hfixed : Commute D.val (component pn ρ (Φ) (i, j) 1).toLinearMap) :
    i = j := by
  have hs := original_component_swapped n eA ρ α D R hact i j
  have hc : D.val * (component pn ρ (Φ) (i, j) 1).toLinearMap * D.inv =
      (component pn ρ (Φ) (i, j) 1).toLinearMap := by
    rw [hfixed.eq, mul_assoc, D.val_inv, mul_one]
  have he : component pn ρ (Φ) (i, j) 1 = component pn ρ (Φ) (j, i) 1 :=
    Representation.IntertwiningMap.ext (hc.symm.trans hs)
  have hp : (Pi.single (i, j) 1 : ∀ p : ι × ι, Matrix (pn p) (pn p) K) =
      Pi.single (j, i) 1 := by
    generalize (Φ) = φ at he
    exact φ.injective he
  have hv := congrArg (fun z : ∀ p, Matrix (pn p) (pn p) K =>
    z (i, j) (xi, xj) (xi, xj)) hp
  by_contra hij
  simpa [hij, Ne.symm hij] using hv

end Feit.TensorPairProjectorDiagonalR19
