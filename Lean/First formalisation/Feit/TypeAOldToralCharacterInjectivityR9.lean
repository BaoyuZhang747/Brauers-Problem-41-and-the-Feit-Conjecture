import Feit.TypeAOldCokernelCharactersR9
import Feit.TypeAOldToralCharacterSurjectivityR9

/-! Characters of the actual native cokernel are evaluations at SAME old
primal torus points. Finite dual separation therefore detects the native
class and proves injectivity of the SAME published dual-character map.
Only the existing registered SAME-U evaluation clause is used. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOldToralCharacterInjectivityR9
open ClassicalBlockRationalDLInterfaceR7 TypeADiagonalLatticesR8
open TypeAOldFieldDegreeR9 TypeAOldNativeToralR9 TypeAOldPrimalTorusHomR9
open ClassicalToralDualityEvaluationInterfaceR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
local notation "n" => ((degree F L p):ℕ)
local notation "hn" => PNat.pos (degree F L p)
local notation "hq" => degree_card F L p
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p n D.graph
local notation "f" => TypeADiagonalPeriodR8.characterEnd (Fin D.n) T.permutation q

theorem class_eq_of_complexCharacter_eq (x z : Character (Fin D.n))
    (h : complexCharacter F L D lower T p psi x=complexCharacter F L D lower T p psi z) :
    Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range x)=
      Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range z) := by
  let G := Multiplicative (Cokernel F L D lower p T)
  letI : Finite G := Finite.of_injective
    (pointEquiv F L D lower p psi T) (pointEquiv F L D lower p psi T).injective
  letI : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite (G := G)⟩
  letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  apply (CommGroup.forall_apply_eq_apply_iff G (M:=ℂ)).mp
  intro chi
  let t := TypeAOldCokernelCharactersR9.primalPoint F L D lower T p n hn psi hq chi
  calc
    chi (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range x))=
        complexCharacter F L D lower T p psi x t :=
      (TypeAOldCokernelCharactersR9.primalPoint_value F L D lower T p n hn psi hq chi x).symm
    _=complexCharacter F L D lower T p psi z t := congrArg (fun theta=>theta t) h
    _=chi (Multiplicative.ofAdd (QuotientAddGroup.mk' (f-1).range z)) :=
      TypeAOldCokernelCharactersR9.primalPoint_value F L D lower T p n hn psi hq chi z

variable (U : PublishedSource F L p psi) (hEval : ToralDualityEvaluationInput F L p psi U)

include hEval in
theorem dualCharacter_injective : Function.Injective (U.dualCharacter D lower T) := by
  intro s t hst
  obtain ⟨x,hx,hxc,hxcolumn⟩ := exists_same_parameter F L D lower p psi U hEval T s
  obtain ⟨z,hz,hzc,hzcolumn⟩ := exists_same_parameter F L D lower p psi U hEval T t
  have hc := class_eq_of_complexCharacter_eq F L D lower T p psi x z
    (hxc.symm.trans (hst.trans hzc))
  exact hx.symm.trans ((congrArg (pointEquiv F L D lower p psi T) hc).trans hz)

include hEval in
theorem dualCharacter_bijective : Function.Bijective (U.dualCharacter D lower T) :=
  ⟨dualCharacter_injective F L D lower T p psi U hEval,
    TypeAOldToralCharacterSurjectivityR9.dualCharacter_surjective F L D lower T p psi U hEval⟩

def characterEquiv : dualTorusPoints F L D lower T ≃ (torusPoints F L D lower T→*ℂˣ) :=
  Equiv.ofBijective (U.dualCharacter D lower T)
    (dualCharacter_bijective F L D lower T p psi U hEval)

end Feit.TypeAOldToralCharacterInjectivityR9
