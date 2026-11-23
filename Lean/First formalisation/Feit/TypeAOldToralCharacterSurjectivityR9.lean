import Feit.TypeAOldNativeToralR9
import Feit.TypeAOldPrimalCharactersR9

/-! Every complex character of the SAME actual primal torus is the
published dual character of a native lattice point of its paired old dual
torus. The already registered SAME-U evaluation clause is the only source
input; the finite field supplies the positive exponent internally. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAOldToralCharacterSurjectivityR9
open ClassicalBlockRationalDLInterfaceR7 TypeADiagonalLatticesR8
open TypeAOldFieldDegreeR9 TypeAOldNativeToralR9
open ClassicalToralDualityEvaluationInterfaceR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi) (hEval : ToralDualityEvaluationInput F L p psi U)
local notation "n" => ((degree F L p):ℕ)
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p n D.graph
local notation "f" => TypeADiagonalPeriodR8.characterEnd (Fin D.n) T.permutation q

include hEval in
theorem exists_native_parameter (chi : torusPoints F L D lower T→*ℂˣ) :
    ∃x:Character (Fin D.n),
      U.dualCharacter D lower T (pointEquiv F L D lower p psi T
        (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range x)))=chi ∧
      U.toralColumn D lower T
        (U.dualCharacter D lower T (pointEquiv F L D lower p psi T
          (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range x))))=
        U.toralColumn D lower T chi := by
  obtain ⟨x,hx⟩ := TypeAOldPrimalCharactersR9.complexCharacter_surjective
    F L D lower T p psi chi
  have he : U.dualCharacter D lower T (pointEquiv F L D lower p psi T
      (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range x)))=chi :=
    (TypeAOldTorusLatticeCharacterR9.dualCharacter_eq F L D lower T p n
      (PNat.pos (degree F L p)) psi (degree_card F L p) U hEval x).trans hx
  exact ⟨x,he,congrArg (U.toralColumn D lower T) he⟩

include hEval in
theorem dualCharacter_surjective : Function.Surjective (U.dualCharacter D lower T) := by
  intro chi
  obtain ⟨x,hx,hcolumn⟩ := exists_native_parameter F L D lower T p psi U hEval chi
  exact ⟨pointEquiv F L D lower p psi T
    (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range x)),hx⟩

end Feit.TypeAOldToralCharacterSurjectivityR9
