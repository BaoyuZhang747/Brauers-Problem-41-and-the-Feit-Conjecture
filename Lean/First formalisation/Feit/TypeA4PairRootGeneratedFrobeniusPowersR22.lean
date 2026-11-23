import Feit.TypeA4PairRootGeneratedFrobeniusR21

/-! Powers of the corrected Frobenius on the SAME root-generated matrix
subgroup. The actual coefficient-fixed positive word remains visible as
the power n*m. No period of that word, or identification with a finite
group or its field automorphism, is assumed or inferred. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRootGeneratedFrobeniusPowersR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairRootGeneratedFrobeniusR21
open MatrixGraphFrobeniusR3

attribute [local instance] rootFintype

variable (k : Type*) [Field k] (p : ℕ) [ExpChar k p] [PerfectRing k p]

theorem coefficientFrobenius_zero (u : rootGenerated k) :
    coefficientAut k (iterateFrobeniusEquiv k p 0) u = u := by
  apply Subtype.ext
  apply Units.ext
  ext a b
  exact iterateFrobeniusEquiv_zero_apply k p (u.val.val a b)

theorem coefficientFrobenius_add (m r : ℕ) (u : rootGenerated k) :
    coefficientAut k (iterateFrobeniusEquiv k p (m + r)) u =
      coefficientAut k (iterateFrobeniusEquiv k p m)
        (coefficientAut k (iterateFrobeniusEquiv k p r) u) := by
  apply Subtype.ext
  apply Units.ext
  ext a b
  exact iterateFrobeniusEquiv_add_apply k p m r (u.val.val a b)

theorem correctedRootFrobenius_apply (n : ℕ) (u : rootGenerated k) :
    correctedRootFrobenius k p n u =
      (positiveLiftInRootGroup k ^ n)⁻¹ *
        coefficientAut k (iterateFrobeniusEquiv k p 1) u *
          positiveLiftInRootGroup k ^ n := by
  simp only [correctedRootFrobenius, MulEquiv.trans_apply, MulAut.conj_apply, inv_inv]

theorem correctedRootFrobenius_pow_apply (n m : ℕ) (u : rootGenerated k) :
    (correctedRootFrobenius k p n ^ m) u =
      (positiveLiftInRootGroup k ^ (n * m))⁻¹ *
        coefficientAut k (iterateFrobeniusEquiv k p m) u *
          positiveLiftInRootGroup k ^ (n * m) := by
  induction m with
  | zero =>
      simp only [pow_zero, MulAut.one_apply, Nat.mul_zero, inv_one,
        coefficientFrobenius_zero, one_mul, mul_one]
  | succ m ih =>
      rw [pow_succ', MulAut.mul_apply, ih, correctedRootFrobenius_apply]
      simp only [map_mul, map_inv, map_pow, coefficientAut_positiveLift]
      rw [← coefficientFrobenius_add]
      simp only [Nat.one_add, Nat.mul_succ, pow_add, mul_inv_rev, mul_assoc]

theorem correctedRootFrobenius_pow (n m : ℕ) :
    correctedRootFrobenius k p n ^ m =
      (coefficientAut k (iterateFrobeniusEquiv k p m)).trans
        (MulAut.conj (positiveLiftInRootGroup k ^ (n * m))⁻¹) := by
  apply MulEquiv.ext
  intro u
  simpa only [MulEquiv.trans_apply, MulAut.conj_apply, inv_inv] using
    correctedRootFrobenius_pow_apply k p n m u

end Feit.TypeA4PairRootGeneratedFrobeniusPowersR22
