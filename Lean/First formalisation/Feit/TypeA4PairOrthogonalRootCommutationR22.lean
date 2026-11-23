import Feit.TypeA4PairMixedRootColumnsR22

/-! Orthogonal simple raising matrices commute on the original carrier.
The literal reflection diamond handles ordinary columns; the original zero
Cartan entry handles every exceptional column. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairOrthogonalRootCommutationR22
open TypeA4PairGlueReflectionR20 TypeA4PairE8ReflectionsR20
open TypeA4PairRootDatumR21 TypeA4PairRootStringsR21 TypeA4PairRankOneStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairRootColumnsR21 TypeA4PairSimpleRootGeometryR22
open TypeA4PairMixedRootColumnsR22

attribute [local instance] rootFintype

theorem orthogonal_reflection_ne_negative (r s t : Root)
    (hrs : pairingHom r.val s.val = 0) (ht : t ≠ negative r) :
    reflectionPerm s t ≠ negative r := by
  intro he
  have hp := (pairing_neg_two_iff r _).mpr he
  rw [pairing_reflected, hrs, mul_zero, sub_zero] at hp
  exact ht ((pairing_neg_two_iff r t).mp hp)

variable (k : Type*) [CommRing k]

theorem orthogonal_raising_cartan (i j l : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = 0) :
    (raisingK k i).mulVecLin ((raisingK k j).mulVecLin (cartanVector k l)) =
      (raisingK k j).mulVecLin ((raisingK k i).mulVecLin (cartanVector k l)) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = 0 :=
    (pairingHom_symmetric _ _).trans hc
  rw [raising_cartan, map_zsmul, raising_root_zero k i _
    (simple_ne_negative j i hij.symm) (by omega), smul_zero,
    raising_cartan, map_zsmul, raising_root_zero k j _
    (simple_ne_negative i j hij) (by omega), smul_zero]

theorem orthogonal_raising_negative (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = 0) :
    (raisingK k i).mulVecLin
        ((raisingK k j).mulVecLin (rootVector k (negative (basisRoot j)))) =
      (raisingK k j).mulVecLin
        ((raisingK k i).mulVecLin (rootVector k (negative (basisRoot j)))) := by
  have hn : negative (basisRoot j) ≠ negative (basisRoot i) := by
    intro he
    exact simple_ne j i hij.symm
      (TypeA4PairOppositeRootParametersR21.negative_involutive.injective he)
  have hp : pairingHom (basisRoot i).val (negative (basisRoot j)).val ≠ -1 := by
    rw [negative_val, map_neg, hc]
    norm_num
  have hC : CartanMatrix.E₈ i j = 0 := by
    simpa only [basisRoot, pairingHom_basis] using hc
  rw [raising_negative, raising_cartan, hC, abs_zero, zero_zsmul,
    raising_root_zero k i _ hn hp, map_zero]

theorem orthogonal_raising_root (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = 0) (s : Root)
    (hsi : s ≠ negative (basisRoot i)) (hsj : s ≠ negative (basisRoot j)) :
    (raisingK k i).mulVecLin ((raisingK k j).mulVecLin (rootVector k s)) =
      (raisingK k j).mulVecLin ((raisingK k i).mulVecLin (rootVector k s)) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = 0 :=
    (pairingHom_symmetric _ _).trans hc
  have hli := orthogonal_reflection_ne_negative (basisRoot i) (basisRoot j) s hc hsi
  have hrj := orthogonal_reflection_ne_negative (basisRoot j) (basisRoot i) s hji hsj
  have pli : pairingHom (basisRoot i).val (reflectionPerm (basisRoot j) s).val =
      pairingHom (basisRoot i).val s.val := by
    rw [pairing_reflected, hc, mul_zero, sub_zero]
  have prj : pairingHom (basisRoot j).val (reflectionPerm (basisRoot i) s).val =
      pairingHom (basisRoot j).val s.val := by
    rw [pairing_reflected, hji, mul_zero, sub_zero]
  by_cases hi : pairingHom (basisRoot i).val s.val = -1
  · by_cases hj : pairingHom (basisRoot j).val s.val = -1
    · rw [raising_root_reflection k j s hj, raising_root_reflection k i _ (pli.trans hi),
        raising_root_reflection k i s hi, raising_root_reflection k j _ (prj.trans hj),
        orthogonal_reflection_diamond _ _ _ hc]
    · rw [raising_root_zero k j s hsj hj, map_zero, raising_root_reflection k i s hi,
        raising_root_zero k j _ hrj (by simpa only [prj] using hj)]
  · by_cases hj : pairingHom (basisRoot j).val s.val = -1
    · rw [raising_root_reflection k j s hj,
        raising_root_zero k i _ hli (by simpa only [pli] using hi),
        raising_root_zero k i s hsi hi, map_zero]
    · rw [raising_root_zero k j s hsj hj, map_zero,
        raising_root_zero k i s hsi hi, map_zero]

theorem orthogonal_raising_commute (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = 0) :
    raisingK k i * raisingK k j = raisingK k j * raisingK k i := by
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [← Matrix.mulVec_mulVec]
  rcases a with l | s
  · exact orthogonal_raising_cartan k i j l hij hc
  · by_cases hsj : s = negative (basisRoot j)
    · subst s
      exact orthogonal_raising_negative k i j hij hc
    · by_cases hsi : s = negative (basisRoot i)
      · subst s
        have hji : pairingHom (basisRoot j).val (basisRoot i).val = 0 :=
          (pairingHom_symmetric _ _).trans hc
        exact (orthogonal_raising_negative k j i hij.symm hji).symm
      · exact orthogonal_raising_root k i j hc s hsi hsj

end Feit.TypeA4PairOrthogonalRootCommutationR22
