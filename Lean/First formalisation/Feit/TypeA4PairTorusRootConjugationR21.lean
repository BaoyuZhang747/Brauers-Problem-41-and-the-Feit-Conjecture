import Feit.TypeA4PairTorusMatricesR21

/-! Actual torus conjugation of the original simple-root parameters.
The two homogeneous matrix identities are derived from the literal root
labels and lattice-character addition, including the exceptional string. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairTorusRootConjugationR21
open TypeA4PairGlueLatticeR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairTorusMatricesR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem character_add (t : glued →+ Additive kˣ) (x y : glued) :
    (t (x + y)).toMul.val = (t x).toMul.val * (t y).toMul.val := by
  exact congrArg (fun u : Additive kˣ => u.toMul.val) (map_add t x y)

theorem character_negative (t : glued →+ Additive kˣ) (r : Root) :
    (t (negative r).val).toMul = (t r.val).toMul⁻¹ := by
  rw [negative_val]
  exact congrArg Additive.toMul (map_neg t r.val)

theorem raising_weight (t : glued →+ Additive kˣ) (i : Fin 8) (a b : Index) :
    (weight k t a).val * raisingK k i a b =
      (t (basisRoot i).val).toMul.val * raisingK k i a b * (weight k t b).val := by
  rcases a with j | r <;> rcases b with l | s
  · simp [raisingK, matrixMap, raising]
  · by_cases h : j = i ∧ s = negative (basisRoot i)
    · rcases h with ⟨rfl, rfl⟩
      simp [raisingK, matrixMap, raising, weight, character_negative]
    · simp [raisingK, matrixMap, raising, h]
  · by_cases h : r = basisRoot i
    · subst r
      simp [raisingK, matrixMap, raising, weight]
    · simp [raisingK, matrixMap, raising, h]
  · by_cases h : r.val = (basisRoot i).val + s.val
    · simp [raisingK, matrixMap, raising, h, weight, character_add]
    · simp [raisingK, matrixMap, raising, h]

theorem dividedSquare_weight (t : glued →+ Additive kˣ) (i : Fin 8) (a b : Index) :
    (weight k t a).val * dividedSquareK k i a b =
      (t (basisRoot i).val).toMul.val ^ 2 * dividedSquareK k i a b *
        (weight k t b).val := by
  rcases a with j | r <;> rcases b with l | s
  · simp [dividedSquareK, matrixMap, dividedSquare]
  · simp [dividedSquareK, matrixMap, dividedSquare]
  · simp [dividedSquareK, matrixMap, dividedSquare]
  · by_cases h : r = basisRoot i ∧ s = negative (basisRoot i)
    · rcases h with ⟨rfl, rfl⟩
      simp [dividedSquareK, matrixMap, dividedSquare, weight, character_negative,
        pow_two, mul_assoc]
    · simp [dividedSquareK, matrixMap, dividedSquare, h]

theorem torus_raising (t : glued →+ Additive kˣ) (i : Fin 8) :
    (torusUnit k t).val * raisingK k i =
      (t (basisRoot i).val).toMul.val • raisingK k i * (torusUnit k t).val := by
  ext a b
  simp only [torusUnit_val, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Pi.smul_apply, smul_eq_mul]
  exact raising_weight k t i a b

theorem torus_dividedSquare (t : glued →+ Additive kˣ) (i : Fin 8) :
    (torusUnit k t).val * dividedSquareK k i =
      (t (basisRoot i).val).toMul.val ^ 2 • dividedSquareK k i * (torusUnit k t).val := by
  ext a b
  simp only [torusUnit_val, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Pi.smul_apply, smul_eq_mul]
  exact dividedSquare_weight k t i a b

theorem torus_rootHom_commutation (t : glued →+ Additive kˣ) (i : Fin 8) (s : k) :
    torusUnit k t * rootHom k i (Multiplicative.ofAdd s) =
      rootHom k i (Multiplicative.ofAdd ((t (basisRoot i).val).toMul.val * s)) *
        torusUnit k t := by
  apply Units.ext
  change (torusUnit k t).val * (rootHom k i (Multiplicative.ofAdd s)).val =
    (rootHom k i (Multiplicative.ofAdd ((t (basisRoot i).val).toMul.val * s))).val *
      (torusUnit k t).val
  rw [rootHom_val, rootHom_val]
  simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm]
  rw [torus_raising, torus_dividedSquare]
  simp only [smul_mul_assoc, smul_smul]
  rw [show s * (t (basisRoot i).val).toMul.val =
    (t (basisRoot i).val).toMul.val * s by ring,
    show s ^ 2 * (t (basisRoot i).val).toMul.val ^ 2 =
      ((t (basisRoot i).val).toMul.val * s) ^ 2 by ring]

theorem torus_rootHom_conjugation (t : glued →+ Additive kˣ) (i : Fin 8) (s : k) :
    torusUnit k t * rootHom k i (Multiplicative.ofAdd s) * (torusUnit k t)⁻¹ =
      rootHom k i (Multiplicative.ofAdd ((t (basisRoot i).val).toMul.val * s)) := by
  rw [torus_rootHom_commutation, mul_inv_cancel_right]

end Feit.TypeA4PairTorusRootConjugationR21
