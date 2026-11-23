import Feit.TensorPairComponentActionR19

/-! The same original swap/opposition action squared preserves every pair
component, including unequal labels. Its matrix action is the separate
conjugation in each factor. No full-generator stability or new correction
unit is assumed. -/
noncomputable section
open scoped TensorProduct Kronecker
namespace Feit.TensorPairSquareActionR19
open TensorProduct SourceHeckeComponentRangeR14 SourceHeckeCornerR2
open RationalHeckeCornerR2 MatrixComponentRangeR14
open TensorPairProjectorDiagonalR19 TensorPairComponentActionR19

private theorem square_conjugate {A : Type*} [Monoid A] (D : Aˣ) (x : A) :
    (D ^ 2).val * x * (D ^ 2).inv = D.val * (D.val * x * D.inv) * D.inv := by
  rw [pow_two]
  change (D.val * D.val) * x * (D.inv * D.inv) =
    D.val * (D.val * x * D.inv) * D.inv
  simp only [mul_assoc]

variable {H ι : Type*} [Ring H] [Algebra ℚ H] [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : H ≃ₐ[ℚ] ∀ i, Matrix (n i) (n i) ℚ)

local notation "pn" => (fun p : ι × ι => n (Prod.fst p) × n (Prod.snd p))
local notation "ET" => SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA

variable {K G V : Type*} [Field K] [CharZero K] [Group G]
  [AddCommGroup V] [Module K V] (ρ : Representation K G V)
  (α : K ⊗[ℚ] (H ⊗[ℚ] H) ≃ₐ[K] Representation.IntertwiningMap ρ ρ)

local notation "Φ" => matrixDecomposition pn (ET) ρ α

variable (D : (Module.End K V)ˣ) (R : Hˣ)
  (hact : ∀ a b : H,
    D.val * (image ρ α (a ⊗ₜ[ℚ] b)).toLinearMap * D.inv =
      (image ρ α (b ⊗ₜ[ℚ] (R.val * a * R.inv))).toLinearMap)

include hact in
theorem square_image_action (a b : H) :
    (D ^ 2).val * (image ρ α (a ⊗ₜ[ℚ] b)).toLinearMap * (D ^ 2).inv =
      (image ρ α ((R.val * a * R.inv) ⊗ₜ[ℚ] (R.val * b * R.inv))).toLinearMap := by
  rw [square_conjugate, hact, hact]

include hact in
theorem square_component_action (i j : ι) (x : Matrix (n i) (n i) ℚ)
    (y : Matrix (n j) (n j) ℚ) :
    (D ^ 2).val * (component pn ρ (Φ) (i, j)
      ((SplitMatrixTensorR2.matrixTensor ℚ (n i) (n j)
        (x ⊗ₜ[ℚ] y)).map (algebraMap ℚ K))).toLinearMap * (D ^ 2).inv =
      (component pn ρ (Φ) (i, j)
        ((SplitMatrixTensorR2.matrixTensor ℚ (n i) (n j)
          ((eA R.val i * x * eA R.inv i) ⊗ₜ[ℚ]
            (eA R.val j * y * eA R.inv j))).map
              (algebraMap ℚ K))).toLinearMap := by
  rw [component_eq_image pn (ET) ρ α (i, j),
    component_eq_image pn (ET) ρ α (i, j),
    pair_component n eA i j, pair_component n eA i j]
  rw [square_image_action ρ α D R hact, mul_supported, mul_supported]

include hact in
theorem square_component_projector (i j : ι) :
    (D ^ 2).val * (component pn ρ (Φ) (i, j) 1).toLinearMap * (D ^ 2).inv =
      (component pn ρ (Φ) (i, j) 1).toLinearMap := by
  rw [square_conjugate, original_component_swapped n eA ρ α D R hact,
    original_component_swapped n eA ρ α D R hact]

include hact in
theorem square_commutes_component_projector (i j : ι) :
    Commute (D ^ 2).val (component pn ρ (Φ) (i, j) 1).toLinearMap := by
  have h := congrArg (fun z : Module.End K V => z * (D ^ 2).val)
    (square_component_projector n eA ρ α D R hact i j)
  exact show (D ^ 2).val * (component pn ρ (Φ) (i, j) 1).toLinearMap =
      (component pn ρ (Φ) (i, j) 1).toLinearMap * (D ^ 2).val from
    by simpa only [mul_assoc, (D ^ 2).inv_val, mul_one] using h

end Feit.TensorPairSquareActionR19
