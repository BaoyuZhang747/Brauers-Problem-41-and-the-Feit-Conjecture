import Feit.TypeA4PairEighthCoefficientBoundR22

/-! The SAME corrected Frobenius preserves the actual eighth coefficient-fixed
subgroup. Its restriction has eighth power one, using the proved full matrix
word period. No algebraic closedness or finite E8 recognition is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairEighthFrobeniusRestrictionR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairRootGeneratedFrobeniusPowersR22 TypeA4PairFiniteCoefficientFixedR22
open TypeA4PairEighthCoefficientBoundR22

attribute [local instance] rootFintype

private theorem power_fixed_stable {G : Type*} [Group G] (D F : MulAut G)
    (m : ℕ) (h : D ^ m = F) (u : G) : F (D u) = D u ↔ F u = u := by
  subst F
  have hcomm := congrArg (fun f : MulAut G => f u) (Commute.pow_self D m).eq
  change (D ^ m) (D u) = D ((D ^ m) u) at hcomm
  rw [hcomm]
  exact D.injective.eq_iff

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  [PerfectRing L p]

theorem correctedRootFrobenius_pow_eight (n : ℕ) :
    correctedRootFrobenius L p n ^ 8 =
      coefficientAut L (iterateFrobeniusEquiv L p 8) := by
  apply MulEquiv.ext
  intro u
  rw [correctedRootFrobenius_pow_apply]
  have h : positiveLiftInRootGroup L ^ (n * 8) = 1 := by
    rw [Nat.mul_comm n 8, pow_mul, positiveLiftInRootGroup_pow_eight, one_pow]
  simp only [h, inv_one, one_mul, mul_one]

theorem corrected_mem_eighth_iff (n : ℕ) (u : rootGenerated L) :
    correctedRootFrobenius L p n u ∈ coefficientFixed L p 8 ↔
      u ∈ coefficientFixed L p 8 := by
  change coefficientAut L (iterateFrobeniusEquiv L p 8)
      (correctedRootFrobenius L p n u) = correctedRootFrobenius L p n u ↔
    coefficientAut L (iterateFrobeniusEquiv L p 8) u = u
  exact power_fixed_stable (correctedRootFrobenius L p n)
    (coefficientAut L (iterateFrobeniusEquiv L p 8)) 8
    (correctedRootFrobenius_pow_eight L p n) u

def eighthAction (n : ℕ) : MulAut (coefficientFixed L p 8) where
  toFun u := ⟨correctedRootFrobenius L p n u.val,
    (corrected_mem_eighth_iff L p n u.val).mpr u.property⟩
  invFun u := ⟨(correctedRootFrobenius L p n).symm u.val,
    (corrected_mem_eighth_iff L p n _).mp (by
      simpa only [MulEquiv.apply_symm_apply] using u.property)⟩
  left_inv u := Subtype.ext ((correctedRootFrobenius L p n).symm_apply_apply u.val)
  right_inv u := Subtype.ext ((correctedRootFrobenius L p n).apply_symm_apply u.val)
  map_mul' u v := Subtype.ext ((correctedRootFrobenius L p n).map_mul u.val v.val)

theorem eighthAction_val (n : ℕ) (u : coefficientFixed L p 8) :
    (eighthAction L p n u).val = correctedRootFrobenius L p n u.val := rfl

theorem eighthAction_pow_val (n m : ℕ) (u : coefficientFixed L p 8) :
    ((eighthAction L p n ^ m) u).val =
      (correctedRootFrobenius L p n ^ m) u.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [pow_succ', MulAut.mul_apply, eighthAction_val, ih]

theorem eighthAction_pow_eight (n : ℕ) : eighthAction L p n ^ 8 = 1 := by
  apply MulEquiv.ext
  intro u
  apply Subtype.ext
  rw [eighthAction_pow_val, correctedRootFrobenius_pow_eight]
  exact u.property

end Feit.TypeA4PairEighthFrobeniusRestrictionR22
