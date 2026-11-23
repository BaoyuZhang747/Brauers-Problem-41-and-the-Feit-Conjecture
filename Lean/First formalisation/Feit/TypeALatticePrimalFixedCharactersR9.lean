import Feit.TypeADiagonalFrobeniusR8

/-! Literal character homomorphisms fixed by the character pullback give
determinant-one diagonal points fixed by the actual signed point map. -/
noncomputable section
open scoped Classical
namespace Feit.TypeALatticePrimalFixedCharactersR9
open TypeADiagonalLatticesR8 TypeADiagonalTorusRepresentationR8 TypeADiagonalFrobeniusR8
variable (I : Type*) [Fintype I] [DecidableEq I] (T : Type*) [CommGroup T]

def tuple (phi : Character I→+Additive T) : DiagonalSL I T :=
  (specialPointsEquiv I T).symm phi

theorem tuple_evaluation (phi : Character I→+Additive T) (x : Character I) :
    evaluate I T (tuple I T phi) x=phi x :=
  congrArg (fun f:Character I→+Additive T=>f x) ((specialPointsEquiv I T).apply_symm_apply phi)

theorem tuple_fixed (e : Equiv.Perm I) (q : ℤ) (phi : Character I→+Additive T)
    (hphi : phi.comp (characterPullback I e q)=phi) :
    specialPointMap I e q T (tuple I T phi)=tuple I T phi := by
  apply (specialPointsEquiv I T).injective
  apply AddMonoidHom.ext
  intro x
  change evaluate I T (specialPointMap I e q T (tuple I T phi)) x=
    evaluate I T (tuple I T phi) x
  rw [special_evaluation,tuple_evaluation,tuple_evaluation]
  exact congrArg (fun f:Character I→+Additive T=>f x) hphi

end Feit.TypeALatticePrimalFixedCharactersR9
