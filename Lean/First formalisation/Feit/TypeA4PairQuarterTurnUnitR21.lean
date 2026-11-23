import Feit.TypeA4PairWeylCartanActionR21
import Feit.TypeA4PairQuarterTurnReflectionWordR20

/-! Products of the actual simple-root matrix units, in the order of the
original lattice word. The certified sixty-letter quarter-turn word acts
on the original Cartan realization by the original glued quarter-turn.
This identifies that action only; it does not assert an order for the unit. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairQuarterTurnUnitR21
open TypeA4PairGlueLatticeR20 TypeA4PairQuarterTurnR20 TypeA4PairE8ReflectionsR20
open TypeA4PairIntegralRootMatricesR21 TypeA4PairSignedWeylActionR21
open TypeA4PairCartanSignsR21 TypeA4PairWeylCartanActionR21
open TypeA4PairQuarterTurnReflectionWordR20 TypeA4QuarterTurnWordCertificateR20

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def wordUnit (w : List (Fin 8)) : (Matrix Index Index k)ˣ :=
  (w.reverse.map (simpleUnit k)).prod

theorem wordUnit_nil : wordUnit k [] = 1 := rfl

theorem wordUnit_cons (i : Fin 8) (w : List (Fin 8)) :
    wordUnit k (i :: w) = wordUnit k w * simpleUnit k i := by
  simp [wordUnit, List.reverse_cons, List.map_append, List.prod_append]

theorem wordUnit_cartanRealization (w : List (Fin 8)) (x : glued) :
    (wordUnit k w).val.mulVecLin (cartanRealization k x) =
      cartanRealization k (wordAction w x) := by
  induction w generalizing x with
  | nil =>
      simp [wordUnit_nil, wordAction_nil]
  | cons i w ih =>
      rw [wordUnit_cons, Units.val_mul, Matrix.mulVecLin_mul,
        LinearMap.comp_apply, simpleUnit_cartanRealization, ih,
        wordAction_cons, LinearEquiv.mul_apply]

def quarterTurnUnit : (Matrix Index Index k)ˣ := wordUnit k reflectionWord

theorem quarterTurnUnit_cartanRealization (x : glued) :
    (quarterTurnUnit k).val.mulVecLin (cartanRealization k x) =
      cartanRealization k (gluedQuarterTurn x) := by
  rw [quarterTurnUnit, wordUnit_cartanRealization, wordAction_reflectionWord]

end Feit.TypeA4PairQuarterTurnUnitR21
