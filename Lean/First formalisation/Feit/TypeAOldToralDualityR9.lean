import Feit.TypeAOldToralCharacterInjectivityR9

/-! The SAME published dual-character function is the group isomorphism
between the original chosen dual torus and the full complex character
group of its paired original primal torus. Multiplicativity follows from
the native integral parametrization and its literal character values. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAOldToralDualityR9
open ClassicalBlockRationalDLInterfaceR7 TypeADiagonalLatticesR8
open TypeAOldFieldDegreeR9 TypeAOldNativeToralR9 TypeAOldPrimalTorusHomR9
open ClassicalToralDualityEvaluationInterfaceR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi) (hEval : ToralDualityEvaluationInput F L p psi U)
local notation "n" => ((degree F L p):ℕ)
local notation "hn" => PNat.pos (degree F L p)
local notation "hq" => degree_card F L p
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p n D.graph
local notation "f" => TypeADiagonalPeriodR8.characterEnd (Fin D.n) T.permutation q

include hEval in
theorem dualCharacter_mul (s t : dualTorusPoints F L D lower T) :
    U.dualCharacter D lower T (s*t)=U.dualCharacter D lower T s*U.dualCharacter D lower T t := by
  obtain ⟨x,hx,hxc,hxcolumn⟩ := exists_same_parameter F L D lower p psi U hEval T s
  obtain ⟨z,hz,hzc,hzcolumn⟩ := exists_same_parameter F L D lower p psi U hEval T t
  have hmul : pointEquiv F L D lower p psi T
      (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range (x+z)))=s*t := by
    rw [map_add]
    change pointEquiv F L D lower p psi T
      (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range x)*
        Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range z))=s*t
    rw [map_mul,hx,hz]
  calc
    U.dualCharacter D lower T (s*t)=U.dualCharacter D lower T
        (pointEquiv F L D lower p psi T
          (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range (x+z)))) :=
      congrArg (U.dualCharacter D lower T) hmul.symm
    _=complexCharacter F L D lower T p psi (x+z) :=
      TypeAOldTorusLatticeCharacterR9.dualCharacter_eq F L D lower T p n hn psi hq U hEval (x+z)
    _=complexCharacter F L D lower T p psi x*complexCharacter F L D lower T p psi z :=
      (TypeAOldPrimalCharactersR9.characterHom F L D lower T p psi).map_mul
        (Multiplicative.ofAdd x) (Multiplicative.ofAdd z)
    _=U.dualCharacter D lower T s*U.dualCharacter D lower T t := by rw [←hxc,←hzc]

def dualCharacterHom : dualTorusPoints F L D lower T→*(torusPoints F L D lower T→*ℂˣ) :=
  MonoidHom.mk' (U.dualCharacter D lower T) (dualCharacter_mul F L D lower T p psi U hEval)

def dualCharacterEquiv : dualTorusPoints F L D lower T≃*(torusPoints F L D lower T→*ℂˣ) :=
  MulEquiv.ofBijective (dualCharacterHom F L D lower T p psi U hEval)
    (TypeAOldToralCharacterInjectivityR9.dualCharacter_bijective F L D lower T p psi U hEval)

end Feit.TypeAOldToralDualityR9
