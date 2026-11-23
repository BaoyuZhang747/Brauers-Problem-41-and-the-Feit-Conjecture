import Feit.TypeAOldTorusLatticePointsR9
import Feit.TypeAReferenceTorusReturnR9
import Feit.TypeACorrectedWordPointsR9
import Feit.MatrixFrobeniusFiniteFieldR6

/-! Actual field-cardinality specialization of full matrix and diagonal
prime words. Arbitrary torus permutation and graph bit are retained. -/
noncomputable section
namespace Feit.TypeAOldPrimeWordR10
open Matrix ClassicalBlockRationalDLInterfaceR7
open TypeAReferenceTorusReturnR9 TypeATorusForwardConjugationR8
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p] (k n : ℕ)
  (hcard : Nat.card F=p^k) (e : Equiv.Perm (Fin n)) (b : Bool)

include hcard in
theorem matrixWord_eq (g : GeneralLinearGroup (Fin n) L) :
    matrixWord L (Fin n) p k b e L g=matrixFrobenius F L n e b g := by
  unfold matrixFrobenius
  rw [MatrixFrobeniusFiniteFieldR6.qFrobenius_eq_iterate F L p k hcard,
    TypeACorrectedWordPointsR9.ambient_polynomial]

include hcard in
theorem diagonalFrobenius_eq (u : Fin n→Lˣ) :
    diagonalFrobenius F L n e b u=
      tupleAction (Fin n) Lˣ e (SignedPrimeTorusDenominatorR8.signedPrimePower p k b) u := by
  funext i
  have he : diagonalFrobenius F L n e b u i=
      ScalarLabelOptionalFieldR7.unitAction L b
        (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L) (u (e.symm i)) := by
    cases b <;> rfl
  rw [he,MatrixFrobeniusFiniteFieldR6.qFrobenius_eq_iterate F L p k hcard,
    TypeAProjectiveTorusWordR8.unitAction_power]
  rfl

end Feit.TypeAOldPrimeWordR10
