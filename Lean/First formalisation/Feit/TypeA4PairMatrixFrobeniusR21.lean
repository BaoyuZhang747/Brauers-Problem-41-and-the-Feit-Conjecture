import Feit.TypeA4PairRootCoefficientActionR21
import Feit.TypeA4PairPositiveLiftUnitR21
import Feit.TypeA4PairOrderFiveMatrixPointR21
import Mathlib.FieldTheory.Perfect

/-! Entrywise coefficient action on the SAME root units, Weyl words and
original torus point. The actual Frobenius equivalence sends the torus to
its explicit prime-power image. No identification with the original finite
group or its field automorphism is supplied or inferred. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairMatrixFrobeniusR21
open TypeA4PairGlueLatticeR20 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootParametersR21 TypeA4PairOppositeRootParametersR21
open TypeA4PairRootCoefficientActionR21 TypeA4PairSignedWeylActionR21
open TypeA4PairQuarterTurnUnitR21 TypeA4PairPositiveLiftUnitR21
open TypeA4PairTorusMatricesR21 TypeA4PairOrderFiveMatrixPointR21
open MatrixGraphFrobeniusR3

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

theorem coefficients_unitNegation (σ : k ≃+* k) (u : (Matrix Index Index k)ˣ) :
    coefficients σ (unitNegation k u) = unitNegation k (coefficients σ u) := by
  apply Units.ext
  ext a b
  rfl

theorem coefficients_oppositeRootHom (σ : k ≃+* k) (i : Fin 8) (t : k) :
    coefficients σ (oppositeRootHom k i (Multiplicative.ofAdd t)) =
      oppositeRootHom k i (Multiplicative.ofAdd (σ t)) := by
  change coefficients σ (unitNegation k (rootHom k i (Multiplicative.ofAdd t))) =
    unitNegation k (rootHom k i (Multiplicative.ofAdd (σ t)))
  rw [coefficients_unitNegation, coefficients_rootHom]

theorem coefficients_simpleUnit (σ : k ≃+* k) (i : Fin 8) :
    coefficients σ (simpleUnit k i) = simpleUnit k i := by
  simp only [simpleUnit, map_mul, coefficients_rootHom, coefficients_oppositeRootHom,
    map_one, map_neg]

theorem coefficients_wordUnit (σ : k ≃+* k) (w : List (Fin 8)) :
    coefficients σ (wordUnit k w) = wordUnit k w := by
  induction w with
  | nil => simp only [wordUnit_nil, map_one]
  | cons i w ih => rw [wordUnit_cons, map_mul, ih, coefficients_simpleUnit]

theorem coefficients_quarterTurnUnit (σ : k ≃+* k) :
    coefficients σ (quarterTurnUnit k) = quarterTurnUnit k :=
  coefficients_wordUnit k σ _

theorem coefficients_positiveLiftUnit (σ : k ≃+* k) :
    coefficients σ (positiveLiftUnit k) = positiveLiftUnit k := by
  rw [positiveLiftUnit, map_mul, coefficients_quarterTurnUnit, coefficients_wordUnit]

theorem coefficients_positiveLift_conjugation (σ : k ≃+* k)
    (u : (Matrix Index Index k)ˣ) :
    coefficients σ ((positiveLiftUnit k)⁻¹ * u * positiveLiftUnit k) =
      (positiveLiftUnit k)⁻¹ * coefficients σ u * positiveLiftUnit k := by
  simp only [map_mul, map_inv, coefficients_positiveLiftUnit]

variable (p : ℕ) [ExpChar k p] [PerfectRing k p]

theorem frobenius_rootHom (m : ℕ) (i : Fin 8) (t : k) :
    coefficients (iterateFrobeniusEquiv k p m) (rootHom k i (Multiplicative.ofAdd t)) =
      rootHom k i (Multiplicative.ofAdd (t ^ (p ^ m))) := by
  exact coefficients_rootHom k (iterateFrobeniusEquiv k p m) i t

theorem frobenius_oppositeRootHom (m : ℕ) (i : Fin 8) (t : k) :
    coefficients (iterateFrobeniusEquiv k p m)
      (oppositeRootHom k i (Multiplicative.ofAdd t)) =
      oppositeRootHom k i (Multiplicative.ofAdd (t ^ (p ^ m))) := by
  exact coefficients_oppositeRootHom k (iterateFrobeniusEquiv k p m) i t

theorem frobenius_torusUnit (m : ℕ) (t : glued →+ Additive kˣ) :
    coefficients (iterateFrobeniusEquiv k p m) (torusUnit k t) =
      torusUnit k t ^ (p ^ m) := by
  apply Units.ext
  rw [coefficients_val]
  change (torusUnit k t).val.map (iterateFrobeniusEquiv k p m) =
    (torusUnit k t).val ^ (p ^ m)
  simp only [torusUnit_val, Matrix.diagonal_pow]
  ext a b
  simp only [Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs
  · rfl
  · exact map_zero _

theorem frobenius_matrixPoint (m : ℕ) {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5) :
    coefficients (iterateFrobeniusEquiv k p m) (matrixPoint hζ) =
      matrixPoint hζ ^ (p ^ m) :=
  frobenius_torusUnit k p m _

end Feit.TypeA4PairMatrixFrobeniusR21
