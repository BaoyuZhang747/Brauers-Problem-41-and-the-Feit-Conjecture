import Feit.TypeA4PairSignedWeylActionR21

/-! The square of the same simple-root unit has the parity sign on each
original root coordinate and fixes every Cartan coordinate. Its fourth power
is therefore the identity matrix over every commutative ring, including
characteristic two. No torus comparison or finite-group identification is used. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairWeylUnitPowersR21
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21 TypeA4PairRootStringsR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootColumnsR21
open TypeA4PairSignedWeylActionR21 TypeA4PairRankOneStringsR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem simpleUnit_sq_root (i : Fin 8) (s : Root) :
    (simpleUnit k i ^ 2).val.mulVecLin (rootVector k s) =
      if pairingHom (basisRoot i).val s.val % 2 = 1 then
        -rootVector k s else rootVector k s := by
  rw [pow_two, Units.val_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply]
  rcases pairing_cases (basisRoot i) s with hp | hp | hp | hp | hp <;>
    norm_num only [simpleUnit_root, pairing_reflection, reflection_twice, hp,
      map_neg, neg_neg, ite_true, ite_false]

theorem simpleUnit_sq_cartan (i j : Fin 8) :
    (simpleUnit k i ^ 2).val.mulVecLin (cartanVector k j) = cartanVector k j := by
  rw [pow_two, Units.val_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply,
    simpleUnit_cartan, map_sub, map_zsmul, simpleUnit_cartan,
    (simpleUnit_exceptional k i).2.1]
  simp

theorem simpleUnit_fourth_root (i : Fin 8) (s : Root) :
    (simpleUnit k i ^ 4).val.mulVecLin (rootVector k s) = rootVector k s := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Units.val_mul,
    Matrix.mulVecLin_mul, LinearMap.comp_apply, simpleUnit_sq_root]
  split_ifs with hp <;>
    simp only [map_neg, simpleUnit_sq_root, hp, ite_true, ite_false, neg_neg]

theorem simpleUnit_fourth_cartan (i j : Fin 8) :
    (simpleUnit k i ^ 4).val.mulVecLin (cartanVector k j) = cartanVector k j := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Units.val_mul,
    Matrix.mulVecLin_mul, LinearMap.comp_apply, simpleUnit_sq_cartan,
    simpleUnit_sq_cartan]

theorem simpleUnit_pow_four (i : Fin 8) : simpleUnit k i ^ 4 = 1 := by
  apply Units.ext
  change (simpleUnit k i ^ 4).val = (1 : Matrix Index Index k)
  apply Matrix.ext_of_mulVec_single
  intro a
  rcases a with j | s
  · simpa only [cartanVector, Matrix.mulVecLin_apply, Matrix.one_mulVec] using
      simpleUnit_fourth_cartan k i j
  · simpa only [rootVector, Matrix.mulVecLin_apply, Matrix.one_mulVec] using
      simpleUnit_fourth_root k i s

end Feit.TypeA4PairWeylUnitPowersR21
