import Feit.E8CubicOriginalRelativeCRTR51
import Feit.E8CubicOriginalFiniteResidualR51

/-! The closure lift used before phase selection restricts to the SAME
finite pure-four automorphism. Consequently the actual descended residual
vanishes at that finite element. The finite ambient level c need not equal
the quotient's phase level a; no closure lift is chosen again here. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicOriginalPureRestrictionR51
open E8CubicOriginalPureFourR51 E8CubicOriginalRelativeCRTR51
  FiniteCyclotomicExponentTests CyclicNormGaloisRestriction

variable (c n : ℕ) [NeZero n] (hcop : Nat.Coprime 3 n)
  (tau : (IntermediateField.restrict
    (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup)
  (hext : ∀ x : cyclotomicField (3 ^ (c + 1) * n),
    tau.val (IntermediateField.inclusion
      (cyclotomicField_le_closure (NeZero.pos (3 ^ (c + 1) * n))) x) =
        IntermediateField.inclusion
          (cyclotomicField_le_closure (NeZero.pos (3 ^ (c + 1) * n)))
            (automorphism (3 ^ (c + 1) * n) (pureUnit c n hcop) x))

include hext

theorem original_pure_four_restriction :
    restriction (cyclotomicField 3) (cyclotomicField (3 ^ (c + 1) * n))
      (cyclotomicField_le_of_dvd
        (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero c)) n))
      (cyclotomicField_le_closure (NeZero.pos (3 ^ (c + 1) * n))) tau =
        originalPureFiniteAutomorphism c n hcop := by
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  apply (IntermediateField.inclusion
    (cyclotomicField_le_closure (NeZero.pos (3 ^ (c + 1) * n)))).injective
  exact (restriction_commutes (cyclotomicField 3) (cyclotomicField (3 ^ (c + 1) * n))
    (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero c)) n))
    (cyclotomicField_le_closure (NeZero.pos (3 ^ (c + 1) * n))) tau x).trans (hext x)

theorem original_finite_residual_pure
    (bE : (IntermediateField.restrict (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero c)) n))).fixingSubgroup →*
        cyclotomicClosureˣ)
    (b : (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup →* cyclotomicClosureˣ)
    (hfactor : bE.comp (restriction (cyclotomicField 3)
      (cyclotomicField (3 ^ (c + 1) * n))
      (cyclotomicField_le_of_dvd
        (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero c)) n))
      (cyclotomicField_le_closure (NeZero.pos (3 ^ (c + 1) * n)))) = b)
    (htau : b tau = 1) : bE (originalPureFiniteAutomorphism c n hcop) = 1 := by
  rw [← original_pure_four_restriction c n hcop tau hext]
  exact (DFunLike.congr_fun hfactor tau).trans htau

end Feit.E8CubicOriginalPureRestrictionR51
