import Feit.TypeA4PairCorrectedFixedFiniteR22
import Feit.TypeA4PairPositiveFourthCertificateR22

/-! The checked fourth power of the original matrix word gives the actual
fourth corrected-Frobenius power and a fourth coefficient bound on the SAME
fixed group. WORK only; no split-E8 or Lang/conjugacy identification. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairFourthCoefficientBoundR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedFrobeniusR21 TypeA4PairRootGeneratedCoefficientsR21
open TypeA4PairFiniteCoefficientFixedR22 TypeA4PairCorrectedFixedFiniteR22
open TypeA4PairPositiveFourthCertificateR22 TypeA4PairRootGeneratedFrobeniusPowersR22

attribute [local instance] rootFintype

theorem positiveLiftInRootGroup_pow_four (L : Type*) [CommRing L] :
    positiveLiftInRootGroup L ^ 4 = 1 := by
  apply Subtype.ext
  exact positiveLiftUnit_pow_four L

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

theorem correctedRootFrobenius_pow_four (n : ℕ) :
    correctedRootFrobenius L p n ^ 4 =
      coefficientAut L (iterateFrobeniusEquiv L p 4) := by
  apply MulEquiv.ext
  intro u
  rw [correctedRootFrobenius_pow_apply]
  have h : positiveLiftInRootGroup L ^ (n * 4) = 1 := by
    rw [Nat.mul_comm n 4, pow_mul, positiveLiftInRootGroup_pow_four, one_pow]
  simp only [h, inv_one, one_mul, mul_one]

theorem correctedFixed_le_four (n : ℕ) :
    correctedFixed L p n ≤ coefficientFixed L p 4 :=
  correctedFixed_le_coefficientFixed L p n 4 (positiveLiftInRootGroup_pow_four L)

theorem correctedFixed_entry (n : ℕ) (u : correctedFixed L p n) (a b : Index) :
    u.val.val.val a b ^ (p ^ 4) = u.val.val.val a b := by
  have hfix := correctedFixed_le_four L p n u.property
  have h := congrArg (fun z : rootGenerated L => z.val.val a b) hfix
  change iterateFrobeniusEquiv L p 4 (u.val.val.val a b) = u.val.val.val a b at h
  simpa only [iterateFrobeniusEquiv_def] using h

theorem correctedFixed_inverse_entry (n : ℕ) (u : correctedFixed L p n) (a b : Index) :
    u.val.val.inv a b ^ (p ^ 4) = u.val.val.inv a b := by
  have hfix := correctedFixed_le_four L p n u.property
  have h := congrArg (fun z : rootGenerated L => z.val.inv a b) hfix
  change iterateFrobeniusEquiv L p 4 (u.val.val.inv a b) = u.val.val.inv a b at h
  simpa only [iterateFrobeniusEquiv_def] using h

end Feit.TypeA4PairFourthCoefficientBoundR23
