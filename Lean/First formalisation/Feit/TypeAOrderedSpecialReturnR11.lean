import Feit.TypeAProductPolynomialPointsR11
import Feit.TypeAOrderedFrameReturnR10

/-! The actual ordered corrected SL product has its original polynomial
return at coordinate zero over every commutative coefficient algebra.
The sole frame normalization is H(0)=1; the return is proved, not assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedSpecialReturnR11
attribute [local instance] TypeAProductSpecialPointsR10.overFiniteLimits
  TypeAProductSpecialPointsR10.groupFiniteLimits
open TypeAProductSpecialPointsR10 TypeAProductPolynomialPointsR11
open TypeAOrderedFrameReturnR10 CycleFactorReversalR9
variable (n : ℕ) (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (b epsilon : Bool)
  (v E : Equiv.Perm I) (H : Fin (n+1) → GeneralLinearGroup I L)
local notation "Gs" => (fun _ : Fin (n+1) => specialScheme L I)

/-- The predecessor as an actual permutation, with the existing function as its toFun. -/
def predecessor : Equiv.Perm (Fin (n+1)) where
  toFun := previous n
  invFun := CycleFactorReversalR9.next n
  left_inv j := by simp [previous, CycleFactorReversalR9.next]
  right_inv j := by simp [previous, CycleFactorReversalR9.next]

def word : End (∏ᶜ Gs) :=
  TypeAProductCorrectedFixedR10.schemeWord L (Fin (n+1)) I p (predecessor n)
    (fun _ => k) (fun j => arrowGraph n b epsilon (previous n j))
    (fun j => arrowPermutation n v E (previous n j))
    (TypeAFramePolynomialConjugationR9.inner (Fin (n+1)) I L p (fun _ => k)
      (fun j => arrowGraph n b epsilon (previous n j))
      (fun j => arrowPermutation n v E (previous n j)) (previous n) H)

theorem zero_point (hH : H 0 = 1) (A : CommAlgCat L)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (∏ᶜ Gs).X) :
    matrixTuple L (Fin (n+1)) I A
      (x ≫ ((word n L I p k b epsilon v E H) ^ (n+1)).hom.hom) 0 =
      TypeATorusForwardConjugationR8.matrixWord L I p (k*(n+1)) epsilon E A
        (matrixTuple L (Fin (n+1)) I A x 0) := by
  have hi := congrFun
    (iterate_point L (Fin (n+1)) I p (predecessor n) (fun _ => k)
      (fun j => arrowGraph n b epsilon (previous n j))
      (fun j => arrowPermutation n v E (previous n j)) H A x (n+1)) 0
  exact hi.trans (framed_primal_return n L I p k b epsilon v E A H hH
    (matrixTuple L (Fin (n+1)) I A x))

end Feit.TypeAOrderedSpecialReturnR11
