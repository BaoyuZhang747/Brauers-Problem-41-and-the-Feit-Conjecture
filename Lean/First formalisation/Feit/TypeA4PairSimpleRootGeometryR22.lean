import Feit.TypeA4PairRankOneStringsR21

/-! Literal distinct-simple-root geometry on the original norm-two lattice.
Orthogonal roots give commuting reflection diamonds; adjacent mixed paths
can only begin at the two exceptional roots. No matrix relation is assumed. -/
noncomputable section
namespace Feit.TypeA4PairSimpleRootGeometryR22
open TypeA4PairGlueLatticeR20 TypeA4PairGlueReflectionR20 TypeA4PairE8ReflectionsR20
open TypeA4PairRootDatumR21 TypeA4PairRootStringsR21 TypeA4PairRankOneStringsR21

theorem simple_pairing_cases (i j : Fin 8) (hij : i ≠ j) :
    pairingHom (basisRoot i).val (basisRoot j).val = 0 ∨
      pairingHom (basisRoot i).val (basisRoot j).val = -1 := by
  change pairingHom (TypeA4PairE8BasisR20.rootBasis i) (TypeA4PairE8BasisR20.rootBasis j) = 0 ∨
    pairingHom (TypeA4PairE8BasisR20.rootBasis i) (TypeA4PairE8BasisR20.rootBasis j) = -1
  simp only [pairingHom_basis]
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide

theorem simple_ne (i j : Fin 8) (hij : i ≠ j) : basisRoot i ≠ basisRoot j := by
  intro h
  have hp := simple_pairing_cases i j hij
  simp only [h, root_pairing_self] at hp
  omega

theorem simple_ne_negative (i j : Fin 8) (hij : i ≠ j) :
    basisRoot i ≠ negative (basisRoot j) := by
  intro h
  have hp := simple_pairing_cases j i hij.symm
  simp only [h, negative_val, map_neg, root_pairing_self] at hp
  omega

theorem pairing_reflected (r s t : Root) :
    pairingHom r.val (reflectionPerm s t).val =
      pairingHom r.val t.val - pairingHom s.val t.val * pairingHom r.val s.val := by
  change pairingHom r.val (t.val - pairingHom s.val t.val • s.val) = _
  rw [map_sub, map_zsmul, Int.zsmul_eq_mul]

theorem orthogonal_reflection_diamond (r s t : Root)
    (hrs : pairingHom r.val s.val = 0) :
    reflectionPerm r (reflectionPerm s t) = reflectionPerm s (reflectionPerm r t) := by
  have hsr : pairingHom s.val r.val = 0 := (pairingHom_symmetric _ _).trans hrs
  apply Subtype.ext
  change (reflectionPerm s t).val - pairingHom r.val (reflectionPerm s t).val • r.val =
    (reflectionPerm r t).val - pairingHom s.val (reflectionPerm r t).val • s.val
  simp only [pairing_reflected, hrs, hsr, mul_zero, sub_zero]
  change (t.val - pairingHom s.val t.val • s.val) - pairingHom r.val t.val • r.val =
    (t.val - pairingHom r.val t.val • r.val) - pairingHom s.val t.val • s.val
  abel

theorem adjacent_lower_raise_extreme (r s t : Root)
    (hrs : pairingHom r.val s.val = -1)
    (hst : pairingHom s.val t.val = 1)
    (hnext : pairingHom r.val (reflectionPerm s t).val = -1) :
    t = negative r := by
  rw [pairing_reflected, hrs, hst] at hnext
  apply (pairing_neg_two_iff r t).mp
  omega

theorem adjacent_raise_lower_extreme (r s t : Root)
    (hrs : pairingHom r.val s.val = -1)
    (hrt : pairingHom r.val t.val = -1)
    (hnext : pairingHom s.val (reflectionPerm r t).val = 1) : t = s := by
  have hsr : pairingHom s.val r.val = -1 := (pairingHom_symmetric _ _).trans hrs
  rw [pairing_reflected, hsr, hrt] at hnext
  apply (pairing_two_iff s t).mp
  omega

theorem distinct_simple_difference_not_root (i j : Fin 8) (hij : i ≠ j) (t : Root) :
    t.val ≠ (basisRoot i).val - (basisRoot j).val := by
  intro ht
  have hp := root_pairing_self t
  rw [ht, pairing_sub_self, root_pairing_self, root_pairing_self] at hp
  have hc := simple_pairing_cases i j hij
  omega

end Feit.TypeA4PairSimpleRootGeometryR22
