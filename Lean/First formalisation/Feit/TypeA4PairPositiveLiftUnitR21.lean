import Feit.TypeA4PairQuarterTurnUnitR21
import Feit.TypeA4PairPositiveLiftReflectionWordR20

/-! The literal positive-lift matrix unit uses the original quarter-turn
word and its existing reversal correction. Its action on the same Cartan
realization is the original gluedPositiveLift. Torus conjugation and the
order of this unit are separate assertions, not consequences used here. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPositiveLiftUnitR21
open TypeA4PairGlueLatticeR20 TypeA4PairQuarterTurnR20 TypeA4PairPositiveLiftR20
open TypeA4PairIntegralRootMatricesR21 TypeA4PairCartanSignsR21
open TypeA4PairQuarterTurnReflectionWordR20 TypeA4PairPositiveLiftReflectionWordR20
open TypeA4PairQuarterTurnUnitR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def positiveLiftUnit : (Matrix Index Index k)ˣ :=
  quarterTurnUnit k * wordUnit k reversalWord

theorem positiveLiftUnit_cartanRealization (x : glued) :
    (positiveLiftUnit k).val.mulVecLin (cartanRealization k x) =
      cartanRealization k (gluedPositiveLift x) := by
  have h := congrArg (fun e : glued ≃ₗ[ℤ] glued => e x) gluedPositiveLift_eq_word
  change gluedPositiveLift x = gluedQuarterTurn (wordAction reversalWord x) at h
  rw [positiveLiftUnit, Units.val_mul, Matrix.mulVecLin_mul,
    LinearMap.comp_apply, wordUnit_cartanRealization, quarterTurnUnit_cartanRealization]
  exact congrArg (cartanRealization k) h.symm

end Feit.TypeA4PairPositiveLiftUnitR21
