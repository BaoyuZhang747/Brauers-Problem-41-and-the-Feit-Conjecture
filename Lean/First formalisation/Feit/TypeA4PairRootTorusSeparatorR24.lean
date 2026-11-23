import Feit.TypeA4PairRootDatumR21
import Mathlib.Algebra.Ring.Commute

/-! A nonexceptional original root has an integral functional vanishing on it
and nonzero on a specified simple root. The separator is constructed from
the actual integral basis; the norm-two calculation takes place in the
integers and places no characteristic restriction on later matrix fields. -/
noncomputable section
namespace Feit.TypeA4PairRootTorusSeparatorR24
open Module TypeA4PairGlueLatticeR20 TypeA4PairGlueReflectionR20
open TypeA4PairE8BasisR20 TypeA4PairRootDatumR21

theorem exists_off_simple_coord (r : Root) (j : Fin 8)
    (hpos : r.val ≠ (basisRoot j).val) (hneg : r.val ≠ -(basisRoot j).val) :
    ∃ l : Fin 8, l ≠ j ∧ rootBasis.coord l r.val ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  let m : ℤ := rootBasis.coord j r.val
  have hv : r.val = m • rootBasis j := by
    calc
      r.val = ∑ l : Fin 8, rootBasis.coord l r.val • rootBasis l := by
        simpa only [Basis.coord_apply] using (rootBasis.sum_repr r.val).symm
      _ = m • rootBasis j := by
        apply Finset.sum_eq_single j
        · intro l hl hlj
          rw [h l hlj, zero_smul]
        · simp
  have hm2 := pairingHom_self r.val r.property
  rw [hv, map_zsmul] at hm2
  rw [pairingHom_symmetric (m • rootBasis j) (rootBasis j), map_zsmul,
    pairingHom_self (rootBasis j) (rootBasis_norm j)] at hm2
  have hm : m * m = 1 := by
    apply mul_right_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    simpa only [zsmul_eq_mul, Int.cast_id, mul_assoc, one_mul] using hm2
  rcases mul_self_eq_one_iff.mp hm with hm | hm
  · apply hpos
    simpa only [hm, one_smul, basisRoot] using hv
  · apply hneg
    simpa only [hm, neg_one_smul, basisRoot] using hv

theorem exists_separator (r : Root) (j : Fin 8)
    (hpos : r.val ≠ (basisRoot j).val) (hneg : r.val ≠ -(basisRoot j).val) :
    ∃ ell : glued →ₗ[ℤ] ℤ, ell r.val = 0 ∧ ell (basisRoot j).val ≠ 0 := by
  obtain ⟨l, hlj, hl⟩ := exists_off_simple_coord r j hpos hneg
  let ell : glued →ₗ[ℤ] ℤ :=
    rootBasis.coord l r.val • rootBasis.coord j -
      rootBasis.coord j r.val • rootBasis.coord l
  refine ⟨ell, ?_, ?_⟩
  · change rootBasis.coord l r.val * rootBasis.coord j r.val -
      rootBasis.coord j r.val * rootBasis.coord l r.val = 0
    ring
  · have hj : ell (basisRoot j).val = rootBasis.coord l r.val := by
      change ell (rootBasis j) = _
      simp only [ell, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        Basis.coord_apply, Basis.repr_self_apply, ite_true, if_neg hlj.symm,
        mul_one, mul_zero, sub_zero]
    rwa [hj]

end Feit.TypeA4PairRootTorusSeparatorR24
