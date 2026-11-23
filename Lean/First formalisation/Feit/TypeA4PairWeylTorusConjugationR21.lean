import Feit.TypeA4PairSignedWeylActionR21
import Feit.TypeA4PairTorusMatricesR21

/-! Conjugation by the same literal simple-root unit pulls back the original
lattice character along its original simple reflection. Both sides are the
constructed matrix units on the same Cartan/root carrier. No torus matching
or identification with an original finite group is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairWeylTorusConjugationR21
open TypeA4PairGlueLatticeR20 TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairE8ReflectionsR20 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootColumnsR21 TypeA4PairSignedWeylActionR21 TypeA4PairTorusMatricesR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem torus_coordinate (t : glued →+ Additive kˣ) (a : Index) :
    (torusUnit k t).val.mulVecLin (Pi.single a 1) =
      (weight k t a).val • Pi.single a 1 := by
  rw [Matrix.mulVecLin_apply, torusUnit_val, Matrix.diagonal_mulVec_single]
  ext b
  by_cases hb : b = a
  · subst b
    simp
  · simp [Pi.single_apply, hb, eq_comm]

theorem torus_cartanVector (t : glued →+ Additive kˣ) (j : Fin 8) :
    (torusUnit k t).val.mulVecLin (cartanVector k j) = cartanVector k j := by
  simpa only [cartanVector, weight, Units.val_one, one_smul] using
    torus_coordinate k t (.inl j)

theorem torus_rootVector (t : glued →+ Additive kˣ) (s : Root) :
    (torusUnit k t).val.mulVecLin (rootVector k s) =
      (t s.val).toMul.val • rootVector k s := by
  simpa only [rootVector, weight] using torus_coordinate k t (.inr s)

theorem reflected_character_root (t : glued →+ Additive kˣ) (i : Fin 8) (s : Root) :
    ((t.comp (simpleReflection i).toLinearMap.toAddMonoidHom)
      (reflectionPerm (basisRoot i) s).val).toMul.val = (t s.val).toMul.val := by
  change (t (simpleReflection i (simpleReflection i s.val))).toMul.val = _
  rw [simpleReflection_involutive i s.val]

theorem simpleUnit_torus_commutation (i : Fin 8) (t : glued →+ Additive kˣ) :
    simpleUnit k i * torusUnit k t =
      torusUnit k (t.comp (simpleReflection i).toLinearMap.toAddMonoidHom) *
        simpleUnit k i := by
  apply Units.ext
  change (simpleUnit k i).val * (torusUnit k t).val =
    (torusUnit k (t.comp (simpleReflection i).toLinearMap.toAddMonoidHom)).val *
      (simpleUnit k i).val
  apply Matrix.ext_of_mulVec_single
  intro a
  change ((simpleUnit k i).val * (torusUnit k t).val).mulVecLin (Pi.single a 1) =
    ((torusUnit k (t.comp (simpleReflection i).toLinearMap.toAddMonoidHom)).val *
      (simpleUnit k i).val).mulVecLin (Pi.single a 1)
  simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply]
  rcases a with j | s
  · change (simpleUnit k i).val.mulVecLin
        ((torusUnit k t).val.mulVecLin (cartanVector k j)) =
      (torusUnit k (t.comp (simpleReflection i).toLinearMap.toAddMonoidHom)).val.mulVecLin
        ((simpleUnit k i).val.mulVecLin (cartanVector k j))
    rw [torus_cartanVector]
    simp only [simpleUnit_cartan, map_sub, map_zsmul, torus_cartanVector]
  · change (simpleUnit k i).val.mulVecLin
        ((torusUnit k t).val.mulVecLin (rootVector k s)) =
      (torusUnit k (t.comp (simpleReflection i).toLinearMap.toAddMonoidHom)).val.mulVecLin
        ((simpleUnit k i).val.mulVecLin (rootVector k s))
    rw [torus_rootVector, map_smul]
    simp only [simpleUnit_root]
    split_ifs with hp <;>
      simp only [map_neg, torus_rootVector, reflected_character_root, smul_neg]

theorem simpleUnit_torus_conjugation (i : Fin 8) (t : glued →+ Additive kˣ) :
    simpleUnit k i * torusUnit k t * (simpleUnit k i)⁻¹ =
      torusUnit k (t.comp (simpleReflection i).toLinearMap.toAddMonoidHom) := by
  rw [simpleUnit_torus_commutation, mul_inv_cancel_right]

theorem simpleUnit_inv_torus_conjugation (i : Fin 8) (t : glued →+ Additive kˣ) :
    (simpleUnit k i)⁻¹ * torusUnit k t * simpleUnit k i =
      torusUnit k (t.comp (simpleReflection i).toLinearMap.toAddMonoidHom) := by
  have ht : (t.comp (simpleReflection i).toLinearMap.toAddMonoidHom).comp
      (simpleReflection i).toLinearMap.toAddMonoidHom = t := by
    apply AddMonoidHom.ext
    intro x
    change t (simpleReflection i (simpleReflection i x)) = t x
    rw [simpleReflection_involutive i x]
  have h := simpleUnit_torus_commutation k i
    (t.comp (simpleReflection i).toLinearMap.toAddMonoidHom)
  rw [ht] at h
  calc
    (simpleUnit k i)⁻¹ * torusUnit k t * simpleUnit k i =
        (simpleUnit k i)⁻¹ * (torusUnit k t * simpleUnit k i) := mul_assoc _ _ _
    _ = (simpleUnit k i)⁻¹ * (simpleUnit k i *
        torusUnit k (t.comp (simpleReflection i).toLinearMap.toAddMonoidHom)) :=
      congrArg (fun x => (simpleUnit k i)⁻¹ * x) h.symm
    _ = torusUnit k (t.comp (simpleReflection i).toLinearMap.toAddMonoidHom) :=
      inv_mul_cancel_left _ _

end Feit.TypeA4PairWeylTorusConjugationR21
