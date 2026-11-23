import Feit.TypeAOldFieldDegreeR9
import Feit.TypeAOldLatticeSeriesR9

/-! The actual finite field supplies its positive prime-power degree.
The native lattice parametrization, original dual character/column and
existing series therefore need no externally supplied exponent match.
The registered SAME-U toral-duality clause remains explicit. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAOldNativeToralR9
open ClassicalBlockRationalDLInterfaceR7 TypeADiagonalLatticesR8
open TypeAOldPrimalTorusHomR9 TypeAOldFieldDegreeR9
open ClassicalToralDualityEvaluationInterfaceR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L) (lower : Bool) (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
local notation "n" => ((degree F L p):ℕ)
local notation "hn" => PNat.pos (degree F L p)
local notation "hq" => degree_card F L p
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p n D.graph

abbrev Cokernel (T : TorusPair F L D lower) :=
  TypeAOldTorusLatticePointsR9.Cokernel F L D lower T p n

def pointEquiv (T : TorusPair F L D lower) :
    Multiplicative (Cokernel F L D lower p T) ≃* dualTorusPoints F L D lower T :=
  TypeAOldTorusLatticeExhaustionR9.pointEquiv F L D lower T p n hn psi hq

variable (U : PublishedSource F L p psi) (hEval : ToralDualityEvaluationInput F L p psi U)

include hEval in
theorem exists_same_parameter (T : TorusPair F L D lower) (s : dualTorusPoints F L D lower T) :
    ∃x : Character (Fin D.n),
      pointEquiv F L D lower p psi T
        (Multiplicative.ofAdd (QuotientAddGroup.mk'
          (TypeADiagonalPeriodR8.characterEnd (Fin D.n) T.permutation q-1).range x))=s ∧
      U.dualCharacter D lower T s=complexCharacter F L D lower T p psi x ∧
      U.toralColumn D lower T (U.dualCharacter D lower T s)=
        U.toralColumn D lower T (complexCharacter F L D lower T p psi x) :=
  TypeAOldTorusLatticeParametrizationR9.exists_same_parameter
    F L D lower T p n hn psi hq U hEval s

include hEval in
theorem mem_series_iff (s : rationalDual F L D lower) (chi : Irr (rationalGroup F L D lower)) :
    chi∈series p psi U D lower s ↔
      ∃ (T : TorusPair F L D lower) (x : Character (Fin D.n)),
        (pointEquiv F L D lower p psi T
          (Multiplicative.ofAdd (QuotientAddGroup.mk'
            (TypeADiagonalPeriodR8.characterEnd (Fin D.n) T.permutation q-1).range x))).val=s ∧
        characterInnerProduct
          (fun g=>(U.toralColumn D lower T (complexCharacter F L D lower T p psi x) g:ℂ))
          (fun g=>chi g)≠0 :=
  TypeAOldLatticeSeriesR9.mem_series_iff F L D lower p n hn psi hq U hEval s chi

end Feit.TypeAOldNativeToralR9
