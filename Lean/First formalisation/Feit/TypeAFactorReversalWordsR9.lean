import Feit.TypeAFactorReversalSchemesR9
import Feit.TypeAProjectiveDualWordR9

/-! Literal factor reversal of the two actual torus lattice pullbacks and
coordinate-ring words. Reindexing changes all arrow labels. Only the factor
permutation is inverted; no Frobenius inverse or source torus is supplied. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAFactorReversalWordsR9
open CycleFactorReversalR9 TypeAFactorReversalSchemesR9
open TypeADiagonalLatticesR8 TypeAProductTorusR8
variable (r : ℕ)

/-- Conjugation of the actual factor permutation by rho, fixing factor zero. -/
def conjugate (p : Equiv.Perm (Index r)) : Equiv.Perm (Index r) :=
  (rho r).trans (p.trans (rho r))

theorem conjugate_successor (j : Index r) :
    conjugate r (TypeAProjectiveDualWordR9.successor r) j=previous r j :=
  rho_next_rho r j

variable (I : Type*) [Fintype I] [DecidableEq I]
variable (p : Equiv.Perm (Index r)) (e : Index r→Equiv.Perm I) (Q : Index r→ℤ)

theorem primal_square (x : Index r→Character I) :
    reverse r (primalPullback (Index r) I p e Q (reverse r x))=
      primalPullback (Index r) I (conjugate r p) (reverse r e) (reverse r Q) x := rfl

theorem opposite_square (y : Index r→Cocharacter I) :
    reverse r (oppositePullback (Index r) I p e Q (reverse r y))=
      oppositePullback (Index r) I (conjugate r p) (reverse r e) (reverse r Q) y := by
  funext j
  change TypeADiagonalFrobeniusR8.cocharacterPush I (e (p.symm (rho r j)))
    (Q (p.symm (rho r j))) (y (rho r (p.symm (rho r j))))=
    TypeADiagonalFrobeniusR8.cocharacterPush I (e (rho r (rho r (p.symm (rho r j)))))
      (Q (rho r (rho r (p.symm (rho r j))))) (y (rho r (p.symm (rho r j))))
  rw [rho_rho]

theorem primal_intertwines (x : Index r→Character I) :
    reverse r (primalPullback (Index r) I p e Q x)=
      primalPullback (Index r) I (conjugate r p) (reverse r e) (reverse r Q) (reverse r x) := by
  simpa only [reverse_reverse] using primal_square r I p e Q (reverse r x)

theorem opposite_intertwines (y : Index r→Cocharacter I) :
    reverse r (oppositePullback (Index r) I p e Q y)=
      oppositePullback (Index r) I (conjugate r p) (reverse r e) (reverse r Q) (reverse r y) := by
  simpa only [reverse_reverse] using opposite_square r I p e Q (reverse r y)

section Coordinates
variable (K : Type) [Field K]
variable (J : Type) [Fintype J] [DecidableEq J]
variable (f : Index r→Equiv.Perm J) (q : Index r→ℤ)

theorem special_coordinate_square :
    (specialCoordinateEquiv r K J).toBialgHom.comp (specialPullback K (Index r) J p f q)=
      (specialPullback K (Index r) J (conjugate r p) (reverse r f) (reverse r q)).comp
        (specialCoordinateEquiv r K J).toBialgHom := by
  ext x : 1
  · change specialCoordinateEquiv r K J
      (specialPullback K (Index r) J p f q (AddMonoidAlgebra.single x 1))=
      specialPullback K (Index r) J (conjugate r p) (reverse r f) (reverse r q)
        (specialCoordinateEquiv r K J (AddMonoidAlgebra.single x 1))
    simp only [specialPullback,AddMonoidAlgebra.mapDomainBialgHom_single,
      special_monomial]
    exact congrArg (fun z=>AddMonoidAlgebra.single z (1 : K))
      (primal_intertwines r J p f q x)
  · ext

theorem projective_coordinate_square :
    (projectiveCoordinateEquiv r K J).toBialgHom.comp (projectivePullback K (Index r) J p f q)=
      (projectivePullback K (Index r) J (conjugate r p) (reverse r f) (reverse r q)).comp
        (projectiveCoordinateEquiv r K J).toBialgHom := by
  ext x : 1
  · change projectiveCoordinateEquiv r K J
      (projectivePullback K (Index r) J p f q (AddMonoidAlgebra.single x 1))=
      projectivePullback K (Index r) J (conjugate r p) (reverse r f) (reverse r q)
        (projectiveCoordinateEquiv r K J (AddMonoidAlgebra.single x 1))
    simp only [projectivePullback,AddMonoidAlgebra.mapDomainBialgHom_single,
      projective_monomial]
    exact congrArg (fun z=>AddMonoidAlgebra.single z (1 : K))
      (opposite_intertwines r J p f q x)
  · ext

end Coordinates
end Feit.TypeAFactorReversalWordsR9
