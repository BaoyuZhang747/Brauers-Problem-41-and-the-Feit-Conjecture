import Feit.TypeA4PairA4FactorWordActionR22
import Feit.TypeA4PairRootGeneratedFrobeniusPowersR22

/-! Iterates of the SAME corrected Frobenius on literal word-root parameters.
The second iterate has opposition on both original A4 coordinates. The fourth
restores the integral label, but retains its actual appended matrix word.
No equality of same-label parameter homomorphisms or matrix period is inferred. -/
noncomputable section
namespace Feit.TypeA4PairA4FactorIteratesR22
open TypeA4PairGlueLatticeR20 TypeA4LatticeOppositionR20
open TypeA4PairRootDatumR21 TypeA4PairQuarterTurnReflectionWordR20
open TypeA4PairPositiveLiftR20 TypeA4PairA4FactorWordActionR22
open TypeA4PairWordRootTransportR22 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairRootGeneratedFrobeniusPowersR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21

attribute [local instance] rootFintype

theorem correctedWord_twice_value (n : ℕ) (hn : n = 1 ∨ n = 3) (x : glued) :
    (wordAction (inverseWord (repeatWord positiveLiftWord (n * 2))) x).val =
      (opposition x.val.1, opposition x.val.2) := by
  rw [wordAction_inverseWord, wordAction_repeatWord, wordAction_positiveLiftWord]
  rcases hn with rfl | rfl
  · change (opposition x.val.1, opposition x.val.2) = _
    rfl
  · change (opposition (opposition (opposition x.val.1)),
      opposition (opposition (opposition x.val.2))) = _
    simp only [opposition_twice]

theorem correctedWord_fourth (n : ℕ) (x : glued) :
    wordAction (inverseWord (repeatWord positiveLiftWord (n * 4))) x = x := by
  rw [wordAction_inverseWord, wordAction_repeatWord, wordAction_positiveLiftWord]
  have hfour : gluedPositiveLift.toIntLinearEquiv ^ 4 = 1 := by
    apply LinearEquiv.ext
    intro y
    change gluedPositiveLift (gluedPositiveLift (gluedPositiveLift (gluedPositiveLift y))) = y
    exact Equiv.congr_fun gluedPositiveLift_four y
  rw [Nat.mul_comm n 4, pow_mul, hfour, one_pow, inv_one]
  rfl

variable (k : Type*) [Field k] (p : ℕ) [ExpChar k p] [PerfectRing k p]

theorem correctedRootFrobenius_pow_wordRoot (n m : ℕ)
    (w : List (Fin 8)) (i : Fin 8) (a : k) :
    (correctedRootFrobenius k p n ^ m) (wordRootInGroup k w i a) =
      wordRootInGroup k (w ++ inverseWord (repeatWord positiveLiftWord (n * m)))
        i ((iterateFrobeniusEquiv k p m) a) := by
  have hD : correctedRootFrobenius k p n ^ m =
      wordCoefficientAut k (iterateFrobeniusEquiv k p m)
        (inverseWord (repeatWord positiveLiftWord (n * m))) := by
    rw [correctedRootFrobenius_pow, wordCoefficientAut,
      wordUnitInRootGroup_inverseWord, wordUnitInRootGroup_positivePower]
  rw [hD]
  exact wordCoefficientAut_root k (iterateFrobeniusEquiv k p m)
    (inverseWord (repeatWord positiveLiftWord (n * m))) w i a

theorem correctedRootFrobenius_twice_wordRoot (n : ℕ) (hn : n = 1 ∨ n = 3)
    (w : List (Fin 8)) (i : Fin 8) (a : k) :
    (correctedRootFrobenius k p n ^ 2) (wordRootInGroup k w i a) =
      wordRootInGroup k (w ++ inverseWord (repeatWord positiveLiftWord (n * 2)))
        i ((iterateFrobeniusEquiv k p 2) a) ∧
    (wordAction (w ++ inverseWord (repeatWord positiveLiftWord (n * 2)))
      (basisRoot i).val).val =
      (opposition (wordAction w (basisRoot i).val).val.1,
        opposition (wordAction w (basisRoot i).val).val.2) := by
  refine ⟨correctedRootFrobenius_pow_wordRoot k p n 2 w i a, ?_⟩
  rw [wordAction_append, LinearEquiv.mul_apply]
  exact correctedWord_twice_value n hn (wordAction w (basisRoot i).val)

theorem correctedRootFrobenius_fourth_wordRoot (n : ℕ)
    (w : List (Fin 8)) (i : Fin 8) (a : k) :
    (correctedRootFrobenius k p n ^ 4) (wordRootInGroup k w i a) =
      wordRootInGroup k (w ++ inverseWord (repeatWord positiveLiftWord (n * 4)))
        i ((iterateFrobeniusEquiv k p 4) a) ∧
    wordAction (w ++ inverseWord (repeatWord positiveLiftWord (n * 4)))
      (basisRoot i).val = wordAction w (basisRoot i).val := by
  refine ⟨correctedRootFrobenius_pow_wordRoot k p n 4 w i a, ?_⟩
  rw [wordAction_append, LinearEquiv.mul_apply]
  exact correctedWord_fourth n (wordAction w (basisRoot i).val)

end Feit.TypeA4PairA4FactorIteratesR22
