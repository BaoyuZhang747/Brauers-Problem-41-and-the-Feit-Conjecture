import Feit.TypeA4PairLoweringColumnsR21
import Feit.DividedQuadraticStringActionR21

/-! The literal simple-root unit word on the original Cartan/root matrix
carrier. Its signed root action and absolute-Cartan action are derived from
the actual columns over every commutative ring. A standard-coroot basis-sign
change and an identification with an original finite group remain separate. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairSignedWeylActionR21
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRankOneStringsR21 TypeA4PairRootColumnsR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairLoweringColumnsR21

attribute [local instance] rootFintype

theorem reflection_twice (r s : Root) : reflectionPerm r (reflectionPerm r s) = s :=
  Subtype.ext (reflection_involutive r.val r.property s.val)

theorem pairing_reflection (r s : Root) :
    pairingHom r.val (reflectionPerm r s).val = -pairingHom r.val s.val :=
  pairingHom_reflection r.val s.val r.property

theorem reflection_negative (r : Root) : reflectionPerm r (negative r) = r :=
  reflection_twice r r

variable (k : Type*) [CommRing k]

def simpleUnit (i : Fin 8) : (Matrix Index Index k)ˣ :=
  rootHom k i (Multiplicative.ofAdd 1) *
    oppositeRootHom k i (Multiplicative.ofAdd (-1)) *
      rootHom k i (Multiplicative.ofAdd 1)

theorem simpleUnit_val (i : Fin 8) :
    (simpleUnit k i).val = (1 + raisingK k i + dividedSquareK k i) *
      (1 - loweringK k i + dividedLoweringK k i) *
        (1 + raisingK k i + dividedSquareK k i) := by
  simp only [simpleUnit, Units.val_mul, rootHom_val, oppositeRootHom_val,
    one_smul, one_pow, neg_one_smul, neg_one_sq, sub_eq_add_neg]

theorem simpleUnit_mulVecLin (i : Fin 8) :
    (simpleUnit k i).val.mulVecLin = DividedQuadraticStringActionR21.word
      (raisingK k i).mulVecLin (loweringK k i).mulVecLin
      (dividedSquareK k i).mulVecLin (dividedLoweringK k i).mulVecLin := by
  let L : Matrix Index Index k ≃ₐ[k] Module.End k (Index → k) := Matrix.toLinAlgEquiv'
  have hL (M : Matrix Index Index k) : L M = M.mulVecLin :=
    LinearMap.ext fun _ => rfl
  calc
    (simpleUnit k i).val.mulVecLin = L (simpleUnit k i).val := (hL _).symm
    _ = DividedQuadraticStringActionR21.word
        (L (raisingK k i)) (L (loweringK k i))
        (L (dividedSquareK k i)) (L (dividedLoweringK k i)) := by
      rw [simpleUnit_val]
      simp only [DividedQuadraticStringActionR21.word, map_mul, map_add, map_sub, map_one]
    _ = _ := by rw [hL, hL, hL, hL]

theorem simpleUnit_exceptional (i : Fin 8) :
    (simpleUnit k i).val.mulVecLin (rootVector k (negative (basisRoot i))) =
        rootVector k (basisRoot i) ∧
      (simpleUnit k i).val.mulVecLin (cartanVector k i) = -cartanVector k i ∧
      (simpleUnit k i).val.mulVecLin (rootVector k (basisRoot i)) =
        rootVector k (negative (basisRoot i)) := by
  have hE : (raisingK k i).mulVecLin (cartanVector k i) =
      (2 : k) • rootVector k (basisRoot i) := by
    simpa only [← Int.cast_smul_eq_zsmul k, Int.cast_ofNat] using raising_own_cartan k i
  have hF : (loweringK k i).mulVecLin (cartanVector k i) =
      (2 : k) • rootVector k (negative (basisRoot i)) := by
    simpa only [← Int.cast_smul_eq_zsmul k, Int.cast_ofNat] using lowering_own_cartan k i
  simp only [simpleUnit_mulVecLin]
  exact DividedQuadraticStringActionR21.exceptional_string
    (raisingK k i).mulVecLin (loweringK k i).mulVecLin
    (dividedSquareK k i).mulVecLin (dividedLoweringK k i).mulVecLin
    (rootVector k (negative (basisRoot i))) (cartanVector k i) (rootVector k (basisRoot i))
    (raising_negative k i) hE (raising_positive k i)
    (dividedSquare_negative k i) (dividedSquare_cartan k i i) (dividedSquare_positive k i)
    (lowering_positive k i) hF (lowering_negative k i)
    (dividedLowering_positive k i) (dividedLowering_cartan k i i) (dividedLowering_negative k i)

theorem simpleUnit_ordinary (i : Fin 8) (s : Root)
    (hp : pairingHom (basisRoot i).val s.val = -1) :
    (simpleUnit k i).val.mulVecLin (rootVector k s) =
        rootVector k (reflectionPerm (basisRoot i) s) ∧
      (simpleUnit k i).val.mulVecLin (rootVector k (reflectionPerm (basisRoot i) s)) =
        -rootVector k s := by
  have ht : pairingHom (basisRoot i).val (reflectionPerm (basisRoot i) s).val = 1 := by
    rw [pairing_reflection, hp]
    norm_num
  have hspos : s ≠ basisRoot i := by
    intro h
    have := (pairing_two_iff (basisRoot i) s).mpr h
    omega
  have hsneg : s ≠ negative (basisRoot i) := by
    intro h
    have := (pairing_neg_two_iff (basisRoot i) s).mpr h
    omega
  have htpos : reflectionPerm (basisRoot i) s ≠ basisRoot i := by
    intro h
    have := (pairing_two_iff (basisRoot i) (reflectionPerm (basisRoot i) s)).mpr h
    omega
  have htneg : reflectionPerm (basisRoot i) s ≠ negative (basisRoot i) := by
    intro h
    have := (pairing_neg_two_iff (basisRoot i) (reflectionPerm (basisRoot i) s)).mpr h
    omega
  have hE : (raisingK k i).mulVecLin (rootVector k s) =
      rootVector k (reflectionPerm (basisRoot i) s) := by
    rw [reflection_of_pairing_neg_one (basisRoot i) s hp]
    exact raising_root_add k i s hp
  have hF : (loweringK k i).mulVecLin (rootVector k (reflectionPerm (basisRoot i) s)) =
      rootVector k s := by
    rw [lowering_root_reflection k i _ ht, reflection_twice]
  simp only [simpleUnit_mulVecLin]
  exact DividedQuadraticStringActionR21.ordinary_string
    (raisingK k i).mulVecLin (loweringK k i).mulVecLin
    (dividedSquareK k i).mulVecLin (dividedLoweringK k i).mulVecLin
    (rootVector k s) (rootVector k (reflectionPerm (basisRoot i) s))
    hE (raising_root_zero k i _ htneg (by omega))
    hF (lowering_root_zero k i s hspos (by omega))
    (dividedSquare_root_zero k i s hsneg) (dividedSquare_root_zero k i _ htneg)
    (dividedLowering_root_zero k i s hspos) (dividedLowering_root_zero k i _ htpos)

theorem simpleUnit_pairing_one (i : Fin 8) (s : Root)
    (hp : pairingHom (basisRoot i).val s.val = 1) :
    (simpleUnit k i).val.mulVecLin (rootVector k s) =
      -rootVector k (reflectionPerm (basisRoot i) s) := by
  have ht : pairingHom (basisRoot i).val (reflectionPerm (basisRoot i) s).val = -1 := by
    rw [pairing_reflection, hp]
  have h := (simpleUnit_ordinary k i (reflectionPerm (basisRoot i) s) ht).2
  simpa only [reflection_twice] using h

theorem simpleUnit_pairing_zero (i : Fin 8) (s : Root)
    (hp : pairingHom (basisRoot i).val s.val = 0) :
    (simpleUnit k i).val.mulVecLin (rootVector k s) = rootVector k s := by
  have hspos : s ≠ basisRoot i := by
    intro h
    have := (pairing_two_iff (basisRoot i) s).mpr h
    omega
  have hsneg : s ≠ negative (basisRoot i) := by
    intro h
    have := (pairing_neg_two_iff (basisRoot i) s).mpr h
    omega
  rw [simpleUnit_mulVecLin]
  exact DividedQuadraticStringActionR21.zero_string
    (raisingK k i).mulVecLin (loweringK k i).mulVecLin
    (dividedSquareK k i).mulVecLin (dividedLoweringK k i).mulVecLin (rootVector k s)
    (raising_root_zero k i s hsneg (by omega)) (lowering_root_zero k i s hspos (by omega))
    (dividedSquare_root_zero k i s hsneg) (dividedLowering_root_zero k i s hspos)

theorem simpleUnit_root (i : Fin 8) (s : Root) :
    (simpleUnit k i).val.mulVecLin (rootVector k s) =
      if pairingHom (basisRoot i).val s.val = 1 then
        -rootVector k (reflectionPerm (basisRoot i) s)
      else rootVector k (reflectionPerm (basisRoot i) s) := by
  rcases pairing_cases (basisRoot i) s with hp | hp | hp | hp | hp
  · rw [if_neg (by omega), (pairing_neg_two_iff (basisRoot i) s).mp hp, reflection_negative]
    exact (simpleUnit_exceptional k i).1
  · rw [if_neg (by omega)]
    exact (simpleUnit_ordinary k i s hp).1
  · rw [if_neg (by omega), reflection_of_pairing_zero (basisRoot i) s hp]
    exact simpleUnit_pairing_zero k i s hp
  · rw [if_pos hp]
    exact simpleUnit_pairing_one k i s hp
  · rw [if_neg (by omega), (pairing_two_iff (basisRoot i) s).mp hp]
    exact (simpleUnit_exceptional k i).2.2

theorem simpleUnit_cartan (i j : Fin 8) :
    (simpleUnit k i).val.mulVecLin (cartanVector k j) =
      cartanVector k j - (|CartanMatrix.E₈ i j| : ℤ) • cartanVector k i := by
  have hE : (raisingK k i).mulVecLin (cartanVector k i) =
      (2 : k) • rootVector k (basisRoot i) := by
    simpa only [← Int.cast_smul_eq_zsmul k, Int.cast_ofNat] using raising_own_cartan k i
  have hF : (loweringK k i).mulVecLin (cartanVector k i) =
      (2 : k) • rootVector k (negative (basisRoot i)) := by
    simpa only [← Int.cast_smul_eq_zsmul k, Int.cast_ofNat] using lowering_own_cartan k i
  have hEj : (raisingK k i).mulVecLin (cartanVector k j) =
      ((|CartanMatrix.E₈ i j| : ℤ) : k) • rootVector k (basisRoot i) := by
    rw [Int.cast_smul_eq_zsmul]
    exact raising_cartan k i j
  have hFj : (loweringK k i).mulVecLin (cartanVector k j) =
      ((|CartanMatrix.E₈ i j| : ℤ) : k) • rootVector k (negative (basisRoot i)) := by
    rw [Int.cast_smul_eq_zsmul]
    exact lowering_cartan k i j
  rw [simpleUnit_mulVecLin, ← Int.cast_smul_eq_zsmul k]
  exact DividedQuadraticStringActionR21.cartan_vector
    (raisingK k i).mulVecLin (loweringK k i).mulVecLin
    (dividedSquareK k i).mulVecLin (dividedLoweringK k i).mulVecLin
    (rootVector k (negative (basisRoot i))) (cartanVector k i) (rootVector k (basisRoot i))
    (cartanVector k j) ((|CartanMatrix.E₈ i j| : ℤ) : k)
    (raising_negative k i) hE (raising_positive k i)
    (dividedSquare_negative k i) (dividedSquare_cartan k i i) (dividedSquare_positive k i)
    (lowering_positive k i) hF (lowering_negative k i)
    (dividedLowering_positive k i) (dividedLowering_cartan k i i) (dividedLowering_negative k i)
    hEj hFj (dividedSquare_cartan k i j) (dividedLowering_cartan k i j)

end Feit.TypeA4PairSignedWeylActionR21
