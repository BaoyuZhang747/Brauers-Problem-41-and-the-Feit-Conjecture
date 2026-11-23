import Feit.TypeAOrderedToralTransportR10
import Feit.TypeAOldToralDualityR9

/-! The transported SAME-U dual character is the literal character-group
isomorphism for every actual ordered torus. Both zero-coordinate maps
are the derived restrictions; the existing old evaluation input is retained.
No intrinsic product DL recognition or new source input is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOrderedToralDualityR10
open Matrix PairedCyclicProductToralDomainR9
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D0 : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
  (r k : ℕ) (hk : 0<k) (b : Bool) (v : Equiv.Perm (Fin D0.n))
  (hv : ∀i j,D0.weight (v i)=D0.weight (v j)↔D0.weight i=D0.weight j)
  (H : Fin (r+1)→GeneralLinearGroup (Fin D0.n) L)
  (hH : ∀j,H j∈GeneralLinearWeightCentralizerR6.centralizer (Fin D0.n) D0.weight L)
  (hcard : Nat.card F=p^(k*(r+1))) (hzero : H 0=1)
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : ClassicalBlockRationalDLInterfaceR7.PublishedSource F L p psi)
  (hEval : ClassicalToralDualityEvaluationInterfaceR7.ToralDualityEvaluationInput F L p psi U)

local notation "P" => TypeAOrderedReturnIdentificationR10.ordered
  F L p D0 r k hk b v hv H hH
local notation "R" => TypeAOrderedReturnIdentificationR10.identification
  F L p D0 r k hk b v hv H hH hcard hzero
local notation "oldPair" => TypeAOrderedTorusZeroR10.torusPair
  F L p D0 r k hk b v hv H hH
local notation "eP" => TypeAOrderedTorusZeroEquivR10.primalEquiv
  F L p D0 r k hk b v hv H hH hcard hzero
local notation "eD" => TypeAOrderedTorusZeroEquivR10.dualEquiv
  F L p D0 r k hk b v hv H hH hcard hzero

def dualCharacterEquiv (lower : Bool) (T : TorusPair L p (PairedWordDatum.raw P) lower) :
    dualTorusPoints L p (PairedWordDatum.raw P) lower T ≃* (torusPoints L p (PairedWordDatum.raw P) lower T →* ℂˣ) :=
  (eD lower T).trans
    ((TypeAOldToralDualityR9.dualCharacterEquiv F L D0 lower
      (oldPair lower T hcard hzero) p psi U hEval).trans
      ((eP lower T).symm.monoidHomCongrLeft))

theorem dualCharacterEquiv_apply (lower : Bool) (T : TorusPair L p (PairedWordDatum.raw P) lower)
    (s : dualTorusPoints L p (PairedWordDatum.raw P) lower T) :
    dualCharacterEquiv F L p D0 r k hk b v hv H hH hcard hzero psi U hEval lower T s =
      TypeAOrderedToralTransportR10.dualCharacter F L p D0 r k hk b v hv H hH hcard hzero
        psi U lower T s := rfl

include hEval in
theorem dualCharacter_bijective (lower : Bool) (T : TorusPair L p (PairedWordDatum.raw P) lower) :
    Function.Bijective (TypeAOrderedToralTransportR10.dualCharacter
      F L p D0 r k hk b v hv H hH hcard hzero psi U lower T) := by
  change Function.Bijective (dualCharacterEquiv
    F L p D0 r k hk b v hv H hH hcard hzero psi U hEval lower T)
  exact (dualCharacterEquiv
    F L p D0 r k hk b v hv H hH hcard hzero psi U hEval lower T).bijective

theorem dualCharacter_value (lower : Bool) (T : TorusPair L p (PairedWordDatum.raw P) lower)
    (s : dualTorusPoints L p (PairedWordDatum.raw P) lower T) (t : torusPoints L p (PairedWordDatum.raw P) lower T) :
    TypeAOrderedToralTransportR10.dualCharacter F L p D0 r k hk b v hv H hH hcard hzero
      psi U lower T s t =
    U.dualCharacter D0 lower (oldPair lower T hcard hzero) (eD lower T s) (eP lower T t) := rfl

end Feit.TypeAOrderedToralDualityR10
