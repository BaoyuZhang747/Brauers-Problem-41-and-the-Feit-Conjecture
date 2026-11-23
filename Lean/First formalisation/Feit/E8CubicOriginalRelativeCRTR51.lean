import Feit.E8CubicOriginalRelativeUnitsR51

/-! Exact CRT coordinates for the original relative finite Galois group.
The pure exponent-four automorphism is identified with (four,1) inside
these same coordinates, before the residual character is constructed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicOriginalRelativeCRTR51
open E8CubicOriginalRelativeUnitsR51 E8CubicOriginalPureFourR51
  E8CubicTernaryUnitKernelR51 FiniteCyclotomicExponentTests

theorem reduction_of_crt (a n : ℕ) (hcop : Nat.Coprime 3 n)
    (u : (ZMod (3 ^ (a + 1) * n))ˣ) :
    ZMod.unitsMap (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n) u =
      ZMod.unitsMap (dvd_pow_self 3 (Nat.succ_ne_zero a))
        (CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1)) u).1 := by
  rw [CyclotomicNormUnit.crtEquiv_fst, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]

def originalKernelCRTEquiv (a n : ℕ) (hcop : Nat.Coprime 3 n) :
    (ZMod.unitsMap (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n)).ker ≃*
      (ZMod.unitsMap (dvd_pow_self 3 (Nat.succ_ne_zero a))).ker × (ZMod n)ˣ where
  toFun u :=
    (⟨(CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1)) u.val).1,
      (reduction_of_crt a n hcop u.val).symm.trans u.property⟩,
      (CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1)) u.val).2)
  invFun v := ⟨(CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))).symm (v.1.val, v.2), by
    change ZMod.unitsMap (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n)
      ((CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))).symm (v.1.val, v.2)) = 1
    rw [reduction_of_crt a n hcop, MulEquiv.apply_symm_apply]
    exact v.1.property⟩
  left_inv u := by
    apply Subtype.ext
    exact (CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))).symm_apply_apply u.val
  right_inv v := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst
        ((CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))).apply_symm_apply (v.1.val, v.2))
    · change (CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))
        ((CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))).symm (v.1.val, v.2))).2 = v.2
      exact congrArg Prod.snd
        ((CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))).apply_symm_apply (v.1.val, v.2))
  map_mul' u v := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst
        ((CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))).map_mul u.val v.val)
    · change (CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1)) (u.val * v.val)).2 =
        (CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1)) u.val).2 *
          (CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1)) v.val).2
      exact congrArg Prod.snd
        ((CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))).map_mul u.val v.val)

def originalRelativeCRTEquiv (a n : ℕ) [NeZero n] (hcop : Nat.Coprime 3 n) :
    (IntermediateField.restrict (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))).fixingSubgroup ≃*
      (ZMod.unitsMap (dvd_pow_self 3 (Nat.succ_ne_zero a))).ker × (ZMod n)ˣ :=
  (originalRelativeExponentEquiv (3 ^ (a + 1) * n)
    (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n)).trans
    (originalKernelCRTEquiv a n hcop)

theorem pureUnit_mod_three (a n : ℕ) (hcop : Nat.Coprime 3 n) :
    ZMod.unitsMap (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n)
      (pureUnit a n hcop) = 1 := by
  rw [reduction_of_crt a n hcop]
  change ZMod.unitsMap (dvd_pow_self 3 (Nat.succ_ne_zero a))
    ((CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1)))
      ((CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))).symm (four a, 1))).1 = 1
  rw [MulEquiv.apply_symm_apply]
  exact four_reduces_to_one a

def originalPureFiniteAutomorphism (a n : ℕ) [NeZero n] (hcop : Nat.Coprime 3 n) :
    (IntermediateField.restrict (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))).fixingSubgroup :=
  ⟨automorphism (3 ^ (a + 1) * n) (pureUnit a n hcop),
    (original_relative_exponent_iff _ _ _).mpr (by
      rw [show exponentEquiv _ (automorphism _ (pureUnit a n hcop)) = pureUnit a n hcop from
        (exponentEquiv _).apply_symm_apply _]
      exact pureUnit_mod_three a n hcop)⟩

theorem originalRelativeCRTEquiv_pure (a n : ℕ) [NeZero n] (hcop : Nat.Coprime 3 n) :
    originalRelativeCRTEquiv a n hcop (originalPureFiniteAutomorphism a n hcop) =
      (⟨four a, four_reduces_to_one a⟩, 1) := by
  apply Prod.ext
  · apply Subtype.ext
    change (CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))
      (exponentEquiv _ (automorphism _ (pureUnit a n hcop)))).1 = four a
    rw [show exponentEquiv _ (automorphism _ (pureUnit a n hcop)) = pureUnit a n hcop from
      (exponentEquiv _).apply_symm_apply _]
    exact congrArg Prod.fst
      ((CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))).apply_symm_apply (four a, 1))
  · change (CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))
      (exponentEquiv _ (automorphism _ (pureUnit a n hcop)))).2 = 1
    rw [show exponentEquiv _ (automorphism _ (pureUnit a n hcop)) = pureUnit a n hcop from
      (exponentEquiv _).apply_symm_apply _]
    exact congrArg Prod.snd
      ((CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))).apply_symm_apply (four a, 1))

end Feit.E8CubicOriginalRelativeCRTR51
