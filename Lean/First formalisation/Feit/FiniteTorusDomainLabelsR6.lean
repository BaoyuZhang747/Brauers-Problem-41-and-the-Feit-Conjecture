import Feit.FiniteTorusDomainActionR6

/-! Inverse pullback of actual dual labels under a commuting automorphism
of the scalar group. Weighted rank is preserved by proved orbit degrees. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteTorusDomainLabelsR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusDomainActionR6

variable {T : Type*} [CommGroup T] (φ a : MulAut T) (hc : Commute φ a)
  (m n : ℕ) [Finite (fixedTorus φ m)]

def forwardLabel (lam : Labels φ m ℂ n) : Labels φ m ℂ n := by
  classical
  let e := dualEquiv φ a hc ℂ m n
  refine ⟨fun o => lam.val (e.symm o), ?_⟩
  rw [← Equiv.sum_comp e (fun o => degree φ m ℂ n o * (lam.val (e.symm o)).card)]
  simp only [Equiv.symm_apply_apply]
  calc
    ∑ o, degree φ m ℂ n (e o) * (lam.val o).card =
        ∑ o, degree φ m ℂ n o * (lam.val o).card := by
      apply Finset.sum_congr rfl
      intro o _
      rw [dualEquiv_degree]
    _ = n := lam.property

def backwardLabel (lam : Labels φ m ℂ n) : Labels φ m ℂ n := by
  classical
  let e := dualEquiv φ a hc ℂ m n
  refine ⟨fun o => lam.val (e o), ?_⟩
  calc
    ∑ o, degree φ m ℂ n o * (lam.val (e o)).card =
        ∑ o, degree φ m ℂ n (e o) * (lam.val (e o)).card := by
      apply Finset.sum_congr rfl
      intro o _
      rw [dualEquiv_degree]
    _ = ∑ o, degree φ m ℂ n o * (lam.val o).card :=
      Equiv.sum_comp e (fun o => degree φ m ℂ n o * (lam.val o).card)
    _ = n := lam.property

def labelsEquiv : Labels φ m ℂ n ≃ Labels φ m ℂ n where
  toFun := forwardLabel φ a hc m n
  invFun := backwardLabel φ a hc m n
  left_inv lam := by
    apply Subtype.ext
    funext o
    exact congrArg lam.val ((dualEquiv φ a hc ℂ m n).symm_apply_apply o)
  right_inv lam := by
    apply Subtype.ext
    funext o
    exact congrArg lam.val ((dualEquiv φ a hc ℂ m n).apply_symm_apply o)

@[simp] theorem labelsEquiv_val (lam : Labels φ m ℂ n) (o : BoundedDualOrbits φ m ℂ n) :
    (labelsEquiv φ a hc m n lam).val o = lam.val ((dualEquiv φ a hc ℂ m n).symm o) := rfl

theorem labelsEquiv_apply (lam : Labels φ m ℂ n) (o : BoundedDualOrbits φ m ℂ n) :
    (labelsEquiv φ a hc m n lam).val (dualEquiv φ a hc ℂ m n o) = lam.val o := by
  rw [labelsEquiv_val, Equiv.symm_apply_apply]

end Feit.FiniteTorusDomainLabelsR6
