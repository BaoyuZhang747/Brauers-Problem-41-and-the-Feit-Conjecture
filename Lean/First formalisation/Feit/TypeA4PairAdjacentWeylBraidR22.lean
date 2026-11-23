import Feit.TypeA4PairWeylCartanActionR21
import Feit.TypeA4PairSimpleRootGeometryR22

/-! Adjacent braid relations for the literal simple matrix units. The root
labels satisfy the original lattice reflection identity, while the signs
occur at the same three integer pairings in reverse order. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairAdjacentWeylBraidR22
open TypeA4PairGlueLatticeR20 TypeA4PairGlueReflectionR20
open TypeA4PairE8BasisR20 TypeA4PairE8ReflectionsR20
open TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootColumnsR21
open TypeA4PairSimpleRootGeometryR22 TypeA4PairSignedWeylActionR21
open TypeA4PairCartanSignsR21 TypeA4PairWeylCartanActionR21

attribute [local instance] rootFintype

theorem reflection_braid (r s : Root) (hc : pairingHom r.val s.val = -1) (x : glued) :
    reflection r.val (reflection s.val (reflection r.val x)) =
      reflection s.val (reflection r.val (reflection s.val x)) := by
  have hsr : pairingHom s.val r.val = -1 := (pairingHom_symmetric _ _).trans hc
  simp only [reflection, map_sub, map_zsmul, root_pairing_self, hc, hsr,
    Int.zsmul_eq_mul]
  module

theorem reflectionPerm_braid (r s t : Root) (hc : pairingHom r.val s.val = -1) :
    reflectionPerm r (reflectionPerm s (reflectionPerm r t)) =
      reflectionPerm s (reflectionPerm r (reflectionPerm s t)) := by
  apply Subtype.ext
  exact reflection_braid r s hc t.val

theorem simpleReflection_braid (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (x : glued) :
    simpleReflection i (simpleReflection j (simpleReflection i x)) =
      simpleReflection j (simpleReflection i (simpleReflection j x)) :=
  reflection_braid (basisRoot i) (basisRoot j) hc x

variable (k : Type*) [CommRing k]

theorem simpleUnit_braid_root (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s : Root) :
    (simpleUnit k i).val.mulVecLin ((simpleUnit k j).val.mulVecLin
        ((simpleUnit k i).val.mulVecLin (rootVector k s))) =
      (simpleUnit k j).val.mulVecLin ((simpleUnit k i).val.mulVecLin
        ((simpleUnit k j).val.mulVecLin (rootVector k s))) := by
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  have hji_s : pairingHom (basisRoot j).val (reflectionPerm (basisRoot i) s).val =
      pairingHom (basisRoot i).val s.val + pairingHom (basisRoot j).val s.val := by
    rw [pairing_reflected, hji]
    ring
  have hij_s : pairingHom (basisRoot i).val (reflectionPerm (basisRoot j) s).val =
      pairingHom (basisRoot i).val s.val + pairingHom (basisRoot j).val s.val := by
    rw [pairing_reflected, hc]
    ring
  have hiji_s : pairingHom (basisRoot i).val
      (reflectionPerm (basisRoot j) (reflectionPerm (basisRoot i) s)).val =
      pairingHom (basisRoot j).val s.val := by
    rw [pairing_reflected, pairing_reflection, hji_s, hc]
    ring
  have hjij_s : pairingHom (basisRoot j).val
      (reflectionPerm (basisRoot i) (reflectionPerm (basisRoot j) s)).val =
      pairingHom (basisRoot i).val s.val := by
    rw [pairing_reflected, pairing_reflection, hij_s, hji]
    ring
  simp only [simpleUnit_root]
  split_ifs
  all_goals simp only [map_neg, simpleUnit_root, hji_s, hij_s]
  all_goals split_ifs
  all_goals simp only [map_neg, simpleUnit_root, hiji_s, hjij_s,
    reflectionPerm_braid _ _ _ hc]
  all_goals split_ifs <;> simp only [neg_neg]

theorem simpleUnit_braid_cartan (i j l : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    (simpleUnit k i).val.mulVecLin ((simpleUnit k j).val.mulVecLin
        ((simpleUnit k i).val.mulVecLin (cartanVector k l))) =
      (simpleUnit k j).val.mulVecLin ((simpleUnit k i).val.mulVecLin
        ((simpleUnit k j).val.mulVecLin (cartanVector k l))) := by
  have h : (simpleUnit k i).val.mulVecLin ((simpleUnit k j).val.mulVecLin
        ((simpleUnit k i).val.mulVecLin (signedCartanVector k l))) =
      (simpleUnit k j).val.mulVecLin ((simpleUnit k i).val.mulVecLin
        ((simpleUnit k j).val.mulVecLin (signedCartanVector k l))) := by
    rw [← cartanRealization_basis]
    simp only [simpleUnit_cartanRealization, simpleReflection_braid i j hc]
  have hs := congrArg (fun v : Index → k => cartanSign l • v) h
  simpa only [← map_zsmul, cartanSign_signedCartanVector] using hs

theorem simpleUnit_braid (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    simpleUnit k i * simpleUnit k j * simpleUnit k i =
      simpleUnit k j * simpleUnit k i * simpleUnit k j := by
  apply Units.ext
  change (simpleUnit k i).val * (simpleUnit k j).val * (simpleUnit k i).val =
    (simpleUnit k j).val * (simpleUnit k i).val * (simpleUnit k j).val
  apply Matrix.ext_of_mulVec_single
  intro a
  simp only [← Matrix.mulVec_mulVec]
  rcases a with l | s
  · exact simpleUnit_braid_cartan k i j l hc
  · exact simpleUnit_braid_root k i j hc s

end Feit.TypeA4PairAdjacentWeylBraidR22
