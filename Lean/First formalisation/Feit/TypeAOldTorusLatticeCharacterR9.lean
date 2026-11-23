import Feit.TypeAOldTorusLatticeEvaluationR9
import Feit.TypeAOldPrimalTorusHomR9

/-! The original published dual character of a constructed native point
is the literal integral lattice character on the SAME primal torus.
The resulting toral-column equality retains the fixed original U. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAOldTorusLatticeCharacterR9
open ClassicalBlockRationalDLInterfaceR7 TypeADiagonalLatticesR8
open TypeAOldTorusLatticePointsR9 TypeAOldPrimalTorusHomR9
open ClassicalToralDualityEvaluationInterfaceR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)
variable (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (hk : 0<k)
  (psi : SourceFiniteFieldConventionR5.Convention L p) (hq : Nat.card F=p^k)
  (U : PublishedSource F L p psi) (hEval : ToralDualityEvaluationInput F L p psi U)
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k D.graph
local notation "f" => TypeADiagonalPeriodR8.characterEnd (Fin D.n) T.permutation q

include hEval in
theorem dualCharacter_eq (x : Character (Fin D.n)) :
    U.dualCharacter D lower T
      (pointHom F L D lower T p k hk psi hq
        (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range x)))=
      complexCharacter F L D lower T p psi x := by
  apply MonoidHom.ext
  intro t
  exact TypeAOldTorusLatticeEvaluationR9.dualCharacter_evaluation
    F L D lower T p k hk psi hq U hEval x t

include hEval in
theorem toralColumn_eq (x : Character (Fin D.n)) :
    U.toralColumn D lower T
      (U.dualCharacter D lower T
        (pointHom F L D lower T p k hk psi hq
          (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range x))))=
      U.toralColumn D lower T (complexCharacter F L D lower T p psi x) := by
  rw [dualCharacter_eq F L D lower T p k hk psi hq U hEval]

end Feit.TypeAOldTorusLatticeCharacterR9
