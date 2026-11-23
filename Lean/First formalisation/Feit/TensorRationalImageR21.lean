import Feit.RationalHeckeCornerR2
import Feit.SplitMatrixTensorR2
import Mathlib.Data.Complex.Basic

/-! The exact rational idempotent image of the given pair of matrix factors,
named as a typed intertwiner before it is used in a dependent range witness. -/

noncomputable section
open scoped TensorProduct
namespace Feit.TensorRationalImageR21
open Representation RationalHeckeCornerR2

variable {G H ι V : Type*} [Group G] [Ring H] [Algebra ℚ H]
  [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : H ≃ₐ[ℚ] ∀ i, Matrix (n i) (n i) ℚ)
  [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
  (α : ℂ ⊗[ℚ] (H ⊗[ℚ] H) ≃ₐ[ℂ] IntertwiningMap ρ ρ)

/-- This is the existing rational image, with its original pair and coordinate. -/
def tensorImage (p : ι × ι) (j : n p.1 × n p.2) : IntertwiningMap ρ ρ :=
  rationalImage (fun q : ι × ι => n q.1 × n q.2)
    (SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA) ρ α p j

theorem tensorImage_eq (p : ι × ι) (j : n p.1 × n p.2) :
    tensorImage n eA ρ α p j =
      rationalImage (fun q : ι × ι => n q.1 × n q.2)
        (SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA) ρ α p j := rfl

end Feit.TensorRationalImageR21
