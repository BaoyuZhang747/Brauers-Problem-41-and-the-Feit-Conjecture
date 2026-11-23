import Feit.FiniteTorusCyclotomicOrbitsR6

/-! The actual Galois permutation of genuine finite dual labels. The action
is inverse pullback on the partition function, and degree preservation is
proved on actual character orbits. No scalar-to-dual identification is used. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteTorusCyclotomicLabelsR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusCyclotomicOrbitsR6

variable {T : Type*} [Group T] (φ : MulAut T) (m n : ℕ)
  [Finite (fixedTorus φ m)] (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)

def forwardLabel (lam : Labels φ m ℂ n) : Labels φ m ℂ n := by
  classical
  let e := boundedEquiv φ m n σ
  refine ⟨fun o => lam.val (e.symm o), ?_⟩
  rw [← Equiv.sum_comp e (fun o => degree φ m ℂ n o * (lam.val (e.symm o)).card)]
  simp only [Equiv.symm_apply_apply]
  calc
    ∑ o, degree φ m ℂ n (e o) * (lam.val o).card =
        ∑ o, degree φ m ℂ n o * (lam.val o).card := by
      apply Finset.sum_congr rfl
      intro o _
      rw [boundedEquiv_degree]
    _ = n := lam.property

def backwardLabel (lam : Labels φ m ℂ n) : Labels φ m ℂ n := by
  classical
  let e := boundedEquiv φ m n σ
  refine ⟨fun o => lam.val (e o), ?_⟩
  calc
    ∑ o, degree φ m ℂ n o * (lam.val (e o)).card =
        ∑ o, degree φ m ℂ n (e o) * (lam.val (e o)).card := by
      apply Finset.sum_congr rfl
      intro o _
      rw [boundedEquiv_degree]
    _ = ∑ o, degree φ m ℂ n o * (lam.val o).card :=
      Equiv.sum_comp e (fun o => degree φ m ℂ n o * (lam.val o).card)
    _ = n := lam.property

def labelsEquiv : Labels φ m ℂ n ≃ Labels φ m ℂ n where
  toFun := forwardLabel φ m n σ
  invFun := backwardLabel φ m n σ
  left_inv lam := by
    apply Subtype.ext
    funext o
    exact congrArg lam.val ((boundedEquiv φ m n σ).symm_apply_apply o)
  right_inv lam := by
    apply Subtype.ext
    funext o
    exact congrArg lam.val ((boundedEquiv φ m n σ).apply_symm_apply o)

@[simp] theorem labelsEquiv_val (lam : Labels φ m ℂ n) (o : BoundedDualOrbits φ m ℂ n) :
    (labelsEquiv φ m n σ lam).val o = lam.val ((boundedEquiv φ m n σ).symm o) := rfl

theorem labelsEquiv_apply (lam : Labels φ m ℂ n) (o : BoundedDualOrbits φ m ℂ n) :
    (labelsEquiv φ m n σ lam).val (boundedEquiv φ m n σ o) = lam.val o := by
  rw [labelsEquiv_val, Equiv.symm_apply_apply]

section Concrete
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

def linearLabels (n : ℕ) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : LinearLabels F L n ≃ LinearLabels F L n :=
  labelsEquiv (scalarFrobenius F L) (commonLevel n) n σ

def unitaryLabels (n : ℕ) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : UnitaryLabels F L n ≃ UnitaryLabels F L n :=
  labelsEquiv (inverseFrobenius F L) (commonLevel n) n σ

end Concrete
end Feit.FiniteTorusCyclotomicLabelsR6
