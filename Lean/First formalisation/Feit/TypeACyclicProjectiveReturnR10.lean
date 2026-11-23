import Feit.TypeACyclicMatrixReturnR10
import Feit.TypeACorrectedWordPointsR9

/-! The actual whole-center PGL quotient of the opposite matrix return.
Every geometric projective point is covered by a GL lift. This point-level
quotient join does not assert an inverse Frobenius over coefficient algebras. -/
noncomputable section
namespace Feit.TypeACyclicProjectiveReturnR10
open Matrix TypeATorusForwardConjugationR8 TypeAPrimeGraphWrapChartsR9
open TypeACyclicMatrixReturnR10 ProjectiveMatrixFrobeniusR7
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p]

theorem action_mk_polynomial (k : ℕ) (b : Bool) (e : Equiv.Perm I)
    (g : GeneralLinearGroup I L) :
    action I L e b (iterateFrobeniusEquiv L p k) (ProjGenLinGroup.mk g)=
      ProjGenLinGroup.mk (matrixWord L I p k b e L g) := by
  rw [action_mk,TypeACorrectedWordPointsR9.ambient_polynomial]

theorem action_iterate_mk_polynomial (k m : ℕ) (b : Bool) (e : Equiv.Perm I)
    (g : GeneralLinearGroup I L) :
    (action I L e b (iterateFrobeniusEquiv L p k))^[m] (ProjGenLinGroup.mk g)=
      ProjGenLinGroup.mk ((matrixWord L I p k b e L)^[m] g) := by
  have hs : Function.Semiconj (ProjGenLinGroup.mk : GeneralLinearGroup I L→ProjGenLinGroup I L)
      (matrixWord L I p k b e L) (action I L e b (iterateFrobeniusEquiv L p k)) :=
    fun x=>(action_mk_polynomial L I p k b e x).symm
  exact (hs.iterate_right m g).symm

/-- Literal reverse-ordered return on every actual projective matrix. -/
theorem dual_return (k n : ℕ) (b epsilon : Bool) (v E : Equiv.Perm I)
    (g : ProjGenLinGroup I L) :
    (action I L v.symm b (iterateFrobeniusEquiv L p k))^[n]
      (action I L (E*(v^n)⁻¹).symm (wrapGraph (n+1) b epsilon)
        (iterateFrobeniusEquiv L p k) g)=
      action I L E.symm epsilon (iterateFrobeniusEquiv L p (k*(n+1))) g := by
  obtain ⟨x,rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [action_mk_polynomial,action_iterate_mk_polynomial,
    TypeAMatrixWordReturnR9.dual_return]
  exact (action_mk_polynomial L I p (k*(n+1)) epsilon E.symm x).symm

/-- Coordinate zero after a complete actual LEFT product cycle. -/
theorem dual_cyclic_return (k n : ℕ) (b epsilon : Bool) (v E : Equiv.Perm I)
    (g : Fin (n+1)→ProjGenLinGroup I L) :
    (left n (action I L v.symm b (iterateFrobeniusEquiv L p k))
      (action I L (E*(v^n)⁻¹).symm (wrapGraph (n+1) b epsilon)
        (iterateFrobeniusEquiv L p k)))^[n+1] g 0=
      action I L E.symm epsilon (iterateFrobeniusEquiv L p (k*(n+1))) (g 0) := by
  rw [left_return]
  exact dual_return L I p k n b epsilon v E (g 0)

end Feit.TypeACyclicProjectiveReturnR10
