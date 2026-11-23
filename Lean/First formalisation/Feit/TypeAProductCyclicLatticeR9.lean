import Feit.TypeAProductLatticePointsR9
import Feit.TypeAProjectiveDualWordR9
import Feit.CyclicLatticeSourcePairingR9

/-! The actual uniform product character word is the manuscript cyclic
shift. Its difference square uses the literal total of prefix pullbacks,
coordinate zero, and insertion at zero on the actual cocharacter lattice.
The scalar period of the return is not asserted in this module. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductCyclicLatticeR9
open TypeADiagonalLatticesR8 TypeADiagonalFrobeniusR8
open CyclicLatticeCokernelR8
variable (I : Type*) [Fintype I] [DecidableEq I]
variable (e : ℕ→Equiv.Perm I) (Q : ℤ)

def arrows (i : ℕ) : AddMonoid.End (Character I) := characterPullback I (e i) Q

def dualArrows (i : ℕ) : AddMonoid.End (Cocharacter I) := cocharacterPush I (e i) Q

def nativeEnd (r : ℕ) : AddMonoid.End (Fin (r+1)→Character I) :=
  TypeAProductPeriodR9.primalEnd (Fin (r+1)) I (TypeAProjectiveDualWordR9.successor r)
    (fun j=>e j.val) Q

def returnEnd (r : ℕ) : AddMonoid.End (Character I) :=
  monodromy (Character I) (arrows I e Q) (arrows I e Q r) r

def dualReturn (r : ℕ) : AddMonoid.End (Cocharacter I) :=
  CyclicOppositeCokernelR8.firstReturn (Cocharacter I)
    (dualArrows I e Q) (dualArrows I e Q r) r

theorem nativeEnd_eq_shift (r : ℕ) :
    nativeEnd I e Q r = shift (Character I) (arrows I e Q) (arrows I e Q r) r := by
  apply AddMonoidHom.ext
  intro x
  funext j
  cases j using Fin.lastCases with
  | last =>
    simp [nativeEnd,TypeAProductPeriodR9.primalEnd,TypeAProductTorusR8.primalPullback,
      TypeAProjectiveDualWordR9.successor,arrows]
  | cast j =>
    simp [nativeEnd,TypeAProductPeriodR9.primalEnd,TypeAProductTorusR8.primalPullback,
      TypeAProjectiveDualWordR9.successor,arrows]

theorem return_adjoint (r : ℕ) (x : Character I) (y : Cocharacter I) :
    pairing I (returnEnd I e Q r x) y=pairing I x (dualReturn I e Q r y) :=
  CyclicLatticeSourcePairingR9.return_adjoint (Character I) (Cocharacter I)
    (pairing I) (arrows I e Q) (arrows I e Q r)
    (dualArrows I e Q) (dualArrows I e Q r)
    (fun i=>pairing_adjoint I (e i) Q) (pairing_adjoint I (e r) Q) r x y

theorem difference_square (r : ℕ) (x : Fin (r+1)→Character I) :
    total (Character I) (arrows I e Q) r ((nativeEnd I e Q r-1) x)=
      (returnEnd I e Q r-1) (CyclicLatticeSourcePairingR9.zeroCoordinate (Character I) r x) := by
  rw [nativeEnd_eq_shift]
  exact total_difference (Character I) (arrows I e Q) (arrows I e Q r) r x

def cokernelMap (r : ℕ) :
    ((Fin (r+1)→Character I) ⧸ (nativeEnd I e Q r-1).range) →+
      (Character I ⧸ (returnEnd I e Q r-1).range) :=
  RationalLatticeDifferenceSquareR9.cokernelMap (Fin (r+1)→Character I) (Character I)
    (nativeEnd I e Q r) (returnEnd I e Q r) (total (Character I) (arrows I e Q) r)
    (CyclicLatticeSourcePairingR9.zeroCoordinate (Character I) r) (difference_square I e Q r)

@[simp] theorem cokernelMap_mk (r : ℕ) (x : Fin (r+1)→Character I) :
    cokernelMap I e Q r (QuotientAddGroup.mk' (nativeEnd I e Q r-1).range x)=
      QuotientAddGroup.mk' (returnEnd I e Q r-1).range
        (∑i,pullPrefix (Character I) (arrows I e Q) i.val (x i)) := rfl

theorem integralPairing_insert (r : ℕ) (x : Fin (r+1)→Character I) (y : Cocharacter I) :
    TypeAProductLatticePointsR9.integralPairing (Fin (r+1)) I x
      (CyclicLatticeCokernelR8.insert (Cocharacter I) r 0 y)=pairing I (x 0) y := by
  change (∑i,pairing I (x i) ((CyclicLatticeCokernelR8.insert (Cocharacter I) r 0 y) i))=_
  simp [CyclicLatticeCokernelR8.insert,Pi.single_apply,apply_ite]

end Feit.TypeAProductCyclicLatticeR9
