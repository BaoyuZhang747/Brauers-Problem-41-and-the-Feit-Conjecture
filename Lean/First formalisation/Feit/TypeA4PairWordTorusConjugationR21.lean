import Feit.TypeA4PairWeylTorusConjugationR21
import Feit.TypeA4PairPositiveLiftUnitR21

/-! Inverse conjugation by the literal simple-unit word pulls back the
original torus character along that same lattice word. The positive-lift
specialization uses its existing two words, with no unit-order premise. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairWordTorusConjugationR21
open TypeA4PairGlueLatticeR20 TypeA4PairQuarterTurnR20 TypeA4PairPositiveLiftR20
open TypeA4PairE8ReflectionsR20 TypeA4PairIntegralRootMatricesR21
open TypeA4PairSignedWeylActionR21 TypeA4PairTorusMatricesR21
open TypeA4PairQuarterTurnReflectionWordR20 TypeA4PairPositiveLiftReflectionWordR20
open TypeA4PairQuarterTurnUnitR21 TypeA4PairPositiveLiftUnitR21
open TypeA4PairWeylTorusConjugationR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem wordUnit_inv_torus_conjugation (w : List (Fin 8))
    (t : glued →+ Additive kˣ) :
    (wordUnit k w)⁻¹ * torusUnit k t * wordUnit k w =
      torusUnit k (t.comp (wordAction w).toLinearMap.toAddMonoidHom) := by
  induction w generalizing t with
  | nil =>
      simpa only [wordUnit_nil, inv_one, one_mul, mul_one] using
        congrArg (torusUnit k) (show t = t.comp
          (wordAction []).toLinearMap.toAddMonoidHom from by apply AddMonoidHom.ext; intro x; rfl)
  | cons i w ih =>
      rw [wordUnit_cons, mul_inv_rev]
      calc
        ((simpleUnit k i)⁻¹ * (wordUnit k w)⁻¹) * torusUnit k t *
            (wordUnit k w * simpleUnit k i) =
            (simpleUnit k i)⁻¹ * ((wordUnit k w)⁻¹ * torusUnit k t *
              wordUnit k w) * simpleUnit k i := by simp only [mul_assoc]
        _ = (simpleUnit k i)⁻¹ * torusUnit k
            (t.comp (wordAction w).toLinearMap.toAddMonoidHom) * simpleUnit k i := by
          rw [ih]
        _ = torusUnit k ((t.comp (wordAction w).toLinearMap.toAddMonoidHom).comp
            (simpleReflection i).toLinearMap.toAddMonoidHom) :=
          simpleUnit_inv_torus_conjugation k i _
        _ = torusUnit k (t.comp (wordAction (i :: w)).toLinearMap.toAddMonoidHom) := by
          apply congrArg (torusUnit k)
          apply AddMonoidHom.ext
          intro x
          change t (wordAction w (simpleReflection i x)) = t (wordAction (i :: w) x)
          rw [wordAction_cons, LinearEquiv.mul_apply]

theorem quarterTurnUnit_inv_torus_conjugation (t : glued →+ Additive kˣ) :
    (quarterTurnUnit k)⁻¹ * torusUnit k t * quarterTurnUnit k =
      torusUnit k (t.comp gluedQuarterTurn.toIntLinearEquiv.toLinearMap.toAddMonoidHom) := by
  rw [quarterTurnUnit, wordUnit_inv_torus_conjugation]
  apply congrArg (torusUnit k)
  apply AddMonoidHom.ext
  intro x
  exact congrArg t (wordAction_reflectionWord x)

theorem positiveLiftUnit_inv_torus_conjugation (t : glued →+ Additive kˣ) :
    (positiveLiftUnit k)⁻¹ * torusUnit k t * positiveLiftUnit k =
      torusUnit k (t.comp gluedPositiveLift.toIntLinearEquiv.toLinearMap.toAddMonoidHom) := by
  rw [positiveLiftUnit, mul_inv_rev]
  calc
    ((wordUnit k reversalWord)⁻¹ * (quarterTurnUnit k)⁻¹) * torusUnit k t *
        (quarterTurnUnit k * wordUnit k reversalWord) =
        (wordUnit k reversalWord)⁻¹ * ((quarterTurnUnit k)⁻¹ * torusUnit k t *
          quarterTurnUnit k) * wordUnit k reversalWord := by simp only [mul_assoc]
    _ = torusUnit k ((t.comp gluedQuarterTurn.toIntLinearEquiv.toLinearMap.toAddMonoidHom).comp
        (wordAction reversalWord).toLinearMap.toAddMonoidHom) := by
      rw [quarterTurnUnit_inv_torus_conjugation, wordUnit_inv_torus_conjugation]
    _ = torusUnit k (t.comp gluedPositiveLift.toIntLinearEquiv.toLinearMap.toAddMonoidHom) := by
      apply congrArg (torusUnit k)
      apply AddMonoidHom.ext
      intro x
      have h := congrArg (fun e : glued ≃ₗ[ℤ] glued => e x) gluedPositiveLift_eq_word
      change gluedPositiveLift x = gluedQuarterTurn (wordAction reversalWord x) at h
      exact congrArg t h.symm

end Feit.TypeA4PairWordTorusConjugationR21
