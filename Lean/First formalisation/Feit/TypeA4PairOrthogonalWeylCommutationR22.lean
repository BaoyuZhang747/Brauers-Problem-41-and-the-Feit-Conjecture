import Feit.TypeA4PairWeylCartanActionR21
import Feit.TypeA4PairSimpleRootGeometryR22

/-! Orthogonal simple units commute on the original root and Cartan columns.
The sign tests are unchanged by the other reflection; no quotient group or
word-independent root parameterization is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairOrthogonalWeylCommutationR22
open TypeA4PairGlueLatticeR20 TypeA4PairGlueReflectionR20
open TypeA4PairE8BasisR20 TypeA4PairE8ReflectionsR20
open TypeA4PairRootDatumR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootColumnsR21 TypeA4PairSimpleRootGeometryR22
open TypeA4PairSignedWeylActionR21 TypeA4PairCartanSignsR21
open TypeA4PairWeylCartanActionR21

attribute [local instance] rootFintype

theorem reflection_commute (r s : Root) (hc : pairingHom r.val s.val = 0) (x : glued) :
    reflection r.val (reflection s.val x) = reflection s.val (reflection r.val x) := by
  have hsr : pairingHom s.val r.val = 0 := (pairingHom_symmetric _ _).trans hc
  simp only [reflection, map_sub, map_zsmul, Int.zsmul_eq_mul,
    hc, hsr, mul_zero, sub_zero]
  abel

theorem simpleReflection_commute (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = 0) (x : glued) :
    simpleReflection i (simpleReflection j x) = simpleReflection j (simpleReflection i x) :=
  reflection_commute (basisRoot i) (basisRoot j) hc x

variable (k : Type*) [CommRing k]

theorem simpleUnit_commute_root (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = 0) (s : Root) :
    (simpleUnit k i).val.mulVecLin ((simpleUnit k j).val.mulVecLin (rootVector k s)) =
      (simpleUnit k j).val.mulVecLin ((simpleUnit k i).val.mulVecLin (rootVector k s)) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = 0 :=
    (pairingHom_symmetric _ _).trans hc
  have hij_s : pairingHom (basisRoot i).val (reflectionPerm (basisRoot j) s).val =
      pairingHom (basisRoot i).val s.val := by
    rw [pairing_reflected, hc, mul_zero, sub_zero]
  have hji_s : pairingHom (basisRoot j).val (reflectionPerm (basisRoot i) s).val =
      pairingHom (basisRoot j).val s.val := by
    rw [pairing_reflected, hji, mul_zero, sub_zero]
  simp only [simpleUnit_root]
  split_ifs
  all_goals simp only [map_neg, simpleUnit_root, hij_s, hji_s,
    orthogonal_reflection_diamond _ _ _ hc]
  all_goals split_ifs <;> simp only [neg_neg]

theorem simpleUnit_commute_cartan (i j l : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = 0) :
    (simpleUnit k i).val.mulVecLin ((simpleUnit k j).val.mulVecLin (cartanVector k l)) =
      (simpleUnit k j).val.mulVecLin ((simpleUnit k i).val.mulVecLin (cartanVector k l)) := by
  have h : (simpleUnit k i).val.mulVecLin
      ((simpleUnit k j).val.mulVecLin (signedCartanVector k l)) =
      (simpleUnit k j).val.mulVecLin
        ((simpleUnit k i).val.mulVecLin (signedCartanVector k l)) := by
    rw [← cartanRealization_basis]
    simp only [simpleUnit_cartanRealization, simpleReflection_commute i j hc]
  have hs := congrArg (fun v : Index → k => cartanSign l • v) h
  simpa only [← map_zsmul, cartanSign_signedCartanVector] using hs

theorem simpleUnit_commute (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = 0) :
    simpleUnit k i * simpleUnit k j = simpleUnit k j * simpleUnit k i := by
  apply Units.ext
  change (simpleUnit k i).val * (simpleUnit k j).val =
    (simpleUnit k j).val * (simpleUnit k i).val
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [← Matrix.mulVec_mulVec]
  rcases a with l | s
  · exact simpleUnit_commute_cartan k i j l hc
  · exact simpleUnit_commute_root k i j hc s

end Feit.TypeA4PairOrthogonalWeylCommutationR22
