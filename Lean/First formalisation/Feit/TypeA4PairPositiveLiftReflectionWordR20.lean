import Feit.TypeA4PairQuarterTurnReflectionWordR20
import Feit.TypeA4PairPositiveLiftR20
import Feit.TypeA4LatticeTranspositionR20

/-! The correction making the actual quarter-turn positive is itself a word
in the SAME original E8 simple reflections. Four existing basis roots are
the negative adjacent roots of the first A4 factor. Their length-ten word
is coordinate reversal, so right correction gives the positive lift. -/
noncomputable section
namespace Feit.TypeA4PairPositiveLiftReflectionWordR20
open TypeADiagonalLatticesR8 TypeA4LatticeCoordinatesR20
open TypeA4PairGlueLatticeR20 TypeA4PairGlueCoordinatesR20
open TypeA4PairGlueFormR20 TypeA4PairGlueReflectionR20
open TypeA4LatticeRationalFormR20 TypeA4LatticeTranspositionR20
open TypeA4LatticeOppositionR20 TypeA4PairPositiveLiftR20
open TypeA4PairQuarterTurnR20 TypeA4PairE8BasisR20
open TypeA4PairE8ReflectionsR20 TypeA4PairCartanCertificateR20
open TypeA4PairQuarterTurnReflectionWordR20

def firstIndex : Fin 4 → Fin 8 := ![1, 3, 2, 0]

theorem rootBasis_first_value (i : Fin 4) :
    (rootBasis (firstIndex i)).val = (root (Fin 5) i.succ i.castSucc, 0) := by
  apply pairCoordinates.injective
  rw [rootBasis_coordinates]
  change canonicalRows (firstIndex i) =
    Fin.append (coordinates (root (Fin 5) i.succ i.castSucc)) (coordinates 0)
  rw [map_zero]
  change canonicalRows (firstIndex i) = Fin.append
    (fun k : Fin 4 =>
      (Pi.single i.succ 1 - Pi.single i.castSucc 1 : Fin 5 → ℤ) k.castSucc -
      (Pi.single i.succ 1 - Pi.single i.castSucc 1 : Fin 5 → ℤ) (Fin.last 4)) (0 : Fin 4 → ℤ)
  funext k
  fin_cases i <;> fin_cases k <;> decide

theorem pairingHom_first (i : Fin 4) (x : glued) :
    pairingHom (rootBasis (firstIndex i)) x =
      pairing (Fin 5) x.val.1 (coroot (Fin 5) i.succ i.castSucc) := by
  apply Int.cast_injective (α := ℚ)
  rw [pairingHom_cast, formHom_apply, rootBasis_first_value]
  change form (root (Fin 5) i.succ i.castSucc) x.val.1 + form 0 x.val.2 = _
  simp only [map_zero, AddMonoidHom.zero_apply, add_zero]
  rw [form_symmetric, form_root_pairing]

theorem simpleReflection_first_value (i : Fin 4) (x : glued) :
    (simpleReflection (firstIndex i) x).val =
      (transposition i.succ i.castSucc x.val.1, x.val.2) := by
  rw [simpleReflection_apply]
  change x.val - pairingHom (rootBasis (firstIndex i)) x •
    (rootBasis (firstIndex i)).val = _
  rw [pairingHom_first, rootBasis_first_value, transposition_apply]
  apply Prod.ext
  · rfl
  · simp

/-- Chronological adjacent swaps; the ambient equivalence product is reversed. -/
def reversalWord : List (Fin 8) :=
  [firstIndex 0, firstIndex 1, firstIndex 2, firstIndex 3,
   firstIndex 0, firstIndex 1, firstIndex 2,
   firstIndex 0, firstIndex 1, firstIndex 0]

theorem wordAction_reversal_value (x : glued) :
    (wordAction reversalWord x).val = (reversal x.val.1, x.val.2) := by
  simp only [reversalWord, wordAction_cons, wordAction_nil,
    LinearEquiv.mul_apply, LinearEquiv.coe_one, id_eq, simpleReflection_first_value]
  apply Prod.ext
  · obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x.val.1
    change classOf (Fin 5) a = x.val.1 at ha
    rw [← ha]
    simp only [transposition_classOf, reversal_classOf]
    apply congrArg (classOf (Fin 5))
    funext k
    fin_cases k <;> rfl
  · rfl

theorem gluedPositiveLift_eq_word :
    gluedPositiveLift.toIntLinearEquiv =
      gluedQuarterTurn.toIntLinearEquiv * wordAction reversalWord := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  change positiveLift x.val = quarterTurn (wordAction reversalWord x).val
  rw [wordAction_reversal_value]
  exact positiveLift_as_right_corrected_quarterTurn x.val

theorem gluedPositiveLift_mem :
    gluedPositiveLift.toIntLinearEquiv ∈
      Subgroup.closure (Set.range simpleReflection) := by
  rw [gluedPositiveLift_eq_word]
  exact Subgroup.mul_mem _ gluedQuarterTurn_mem (wordAction_mem reversalWord)

theorem gluedPositiveLift_pow_mem (n : ℕ) :
    gluedPositiveLift.toIntLinearEquiv ^ n ∈
      Subgroup.closure (Set.range simpleReflection) :=
  Subgroup.pow_mem _ gluedPositiveLift_mem n

end Feit.TypeA4PairPositiveLiftReflectionWordR20
