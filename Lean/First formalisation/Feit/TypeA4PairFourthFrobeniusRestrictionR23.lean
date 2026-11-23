import Feit.TypeA4PairFourthCoefficientBoundR23

/-! WORK: restrict the SAME corrected Frobenius to its actual fourth
coefficient-fixed subgroup using the checked fourth power. The resulting
automorphism has fourth power one; no Lang/conjugacy or E8 identification. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairFourthFrobeniusRestrictionR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairRootGeneratedFrobeniusPowersR22 TypeA4PairFiniteCoefficientFixedR22
open TypeA4PairFourthCoefficientBoundR23

attribute [local instance] rootFintype

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  [PerfectRing L p]

theorem corrected_mem_four_iff (n : ℕ) (u : rootGenerated L) :
    correctedRootFrobenius L p n u ∈ coefficientFixed L p 4 ↔
      u ∈ coefficientFixed L p 4 := by
  change coefficientAut L (iterateFrobeniusEquiv L p 4)
      (correctedRootFrobenius L p n u) = correctedRootFrobenius L p n u ↔
    coefficientAut L (iterateFrobeniusEquiv L p 4) u = u
  have hcomm := congrArg (fun f : MulAut (rootGenerated L) => f u)
    (Commute.pow_self (correctedRootFrobenius L p n) 4).eq
  rw [correctedRootFrobenius_pow_four] at hcomm
  change coefficientAut L (iterateFrobeniusEquiv L p 4)
      (correctedRootFrobenius L p n u) =
    correctedRootFrobenius L p n (coefficientAut L (iterateFrobeniusEquiv L p 4) u) at hcomm
  rw [hcomm]
  exact (correctedRootFrobenius L p n).injective.eq_iff

def fourthAction (n : ℕ) : MulAut (coefficientFixed L p 4) where
  toFun u := ⟨correctedRootFrobenius L p n u.val,
    (corrected_mem_four_iff L p n u.val).mpr u.property⟩
  invFun u := ⟨(correctedRootFrobenius L p n).symm u.val,
    (corrected_mem_four_iff L p n _).mp (by
      simpa only [MulEquiv.apply_symm_apply] using u.property)⟩
  left_inv u := Subtype.ext ((correctedRootFrobenius L p n).symm_apply_apply u.val)
  right_inv u := Subtype.ext ((correctedRootFrobenius L p n).apply_symm_apply u.val)
  map_mul' u v := Subtype.ext ((correctedRootFrobenius L p n).map_mul u.val v.val)

theorem fourthAction_val (n : ℕ) (u : coefficientFixed L p 4) :
    (fourthAction L p n u).val = correctedRootFrobenius L p n u.val := rfl

theorem fourthAction_pow_val (n m : ℕ) (u : coefficientFixed L p 4) :
    ((fourthAction L p n ^ m) u).val =
      (correctedRootFrobenius L p n ^ m) u.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [pow_succ', MulAut.mul_apply, fourthAction_val, ih]

theorem fourthAction_pow_four (n : ℕ) : fourthAction L p n ^ 4 = 1 := by
  apply MulEquiv.ext
  intro u
  apply Subtype.ext
  rw [fourthAction_pow_val, correctedRootFrobenius_pow_four]
  exact u.property

end Feit.TypeA4PairFourthFrobeniusRestrictionR23
