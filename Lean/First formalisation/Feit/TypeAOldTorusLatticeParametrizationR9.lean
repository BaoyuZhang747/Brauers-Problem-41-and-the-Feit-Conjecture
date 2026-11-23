import Feit.TypeAOldTorusLatticeExhaustionR9
import Feit.TypeAOldTorusLatticeCharacterR9

/-! Every point of the SAME old dual torus has an integral lattice parameter
whose actual published dual character and toral column are the literal
lattice character and column. The only source clause is the already
registered toral-duality evaluation at the unchanged U and psi. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAOldTorusLatticeParametrizationR9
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
theorem exists_same_parameter (s : dualTorusPoints F L D lower T) :
    ∃x : Character (Fin D.n),
      pointHom F L D lower T p k hk psi hq
        (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range x))=s ∧
      U.dualCharacter D lower T s=complexCharacter F L D lower T p psi x ∧
      U.toralColumn D lower T (U.dualCharacter D lower T s)=
        U.toralColumn D lower T (complexCharacter F L D lower T p psi x) := by
  obtain ⟨x,hx⟩ := TypeAOldTorusLatticeExhaustionR9.exists_integral_parameter
    F L D lower T p k hk psi hq s
  refine ⟨x,hx,?_,?_⟩
  · rw [←hx]
    exact TypeAOldTorusLatticeCharacterR9.dualCharacter_eq
      F L D lower T p k hk psi hq U hEval x
  · rw [←hx]
    exact TypeAOldTorusLatticeCharacterR9.toralColumn_eq
      F L D lower T p k hk psi hq U hEval x

end Feit.TypeAOldTorusLatticeParametrizationR9
