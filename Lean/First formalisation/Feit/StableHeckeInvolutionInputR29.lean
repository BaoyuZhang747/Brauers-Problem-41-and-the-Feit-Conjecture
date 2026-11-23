import Feit.HeckeRationalComponentSemilinearR16

/-! Precise independently cited stable-module consequence for the same
specialized extended Hecke algebra. Geck's published result supplies splitness
of the crossed algebra; its elementary stable-simple-module consequence
supplies the involution below. The authentic application fixes the type-F4
equal-parameter Hecke algebra, its diagram involution, and k=Q(sqrt2).
No existence is asserted for arbitrary algebras, and neither the original
group operator, a selected group character, inertia, extension nor return
occurs in this background input. -/

noncomputable section
open scoped TensorProduct
namespace Feit.StableHeckeInvolutionInputR29
open StandardMatrixProductCornerR2 RationalMatrixBaseChangeR2

variable (k : Type*) [Field k] [CharZero k]
  {A ι : Type*} [Ring A] [Algebra ℚ A] [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n) (theta : A ≃ₐ[ℚ] A)

def scalarDiagram : MatrixProduct (K := k) n ≃ₐ[k] MatrixProduct (K := k) n :=
  ((splitBaseChange k n eA).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : k ≃ₐ[k] k) theta)).trans
      (splitBaseChange k n eA)

theorem scalarDiagram_tmul (c : k) (a : A) :
    scalarDiagram k n eA theta (splitBaseChange k n eA (c ⊗ₜ[ℚ] a)) =
      splitBaseChange k n eA (c ⊗ₜ[ℚ] theta a) := by
  simp [scalarDiagram, Algebra.TensorProduct.congr_apply]

def Input : Prop :=
  ∀ i : ι,
    theta (eA.symm (Pi.single i (1 : Matrix (n i) (n i) ℚ))) =
      eA.symm (Pi.single i (1 : Matrix (n i) (n i) ℚ)) →
    ∃ J : (Matrix (n i) (n i) k)ˣ,
      J ^ 2 = 1 ∧
      ∀ M : Matrix (n i) (n i) k,
        scalarDiagram k n eA theta (Pi.single i M) =
          Pi.single i (J.val * M * J.inv)

end Feit.StableHeckeInvolutionInputR29
