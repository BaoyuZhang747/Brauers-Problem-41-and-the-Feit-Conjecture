import Feit.TypeA4PairCorrectedFixedFiniteR22
import Feit.TypeA4PairPositiveLiftUnitPeriodR22

/-! The actual full-matrix eighth-power theorem gives an explicit coefficient
bound for every corrected-fixed subgroup of the SAME root-generated group.
No fourth-power identity, exact word order or finite E8 identification is used. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairEighthCoefficientBoundR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedFrobeniusR21 TypeA4PairRootGeneratedCoefficientsR21
open TypeA4PairFiniteCoefficientFixedR22 TypeA4PairCorrectedFixedFiniteR22
open TypeA4PairPositiveLiftUnitPeriodR22

attribute [local instance] rootFintype

theorem positiveLiftInRootGroup_pow_eight (L : Type*) [CommRing L] :
    positiveLiftInRootGroup L ^ 8 = 1 := by
  apply Subtype.ext
  exact positiveLiftUnit_pow_eight L

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

theorem correctedFixed_le_eighth (n : ℕ) :
    correctedFixed L p n ≤ coefficientFixed L p 8 :=
  correctedFixed_le_coefficientFixed L p n 8 (positiveLiftInRootGroup_pow_eight L)

theorem correctedFixed_entry (n : ℕ) (u : correctedFixed L p n) (a b : Index) :
    u.val.val.val a b ^ (p ^ 8) = u.val.val.val a b := by
  have hfix := correctedFixed_le_eighth L p n u.property
  have h := congrArg (fun z : rootGenerated L => z.val.val a b) hfix
  change iterateFrobeniusEquiv L p 8 (u.val.val.val a b) = u.val.val.val a b at h
  simpa only [iterateFrobeniusEquiv_def] using h

theorem correctedFixed_inverse_entry (n : ℕ) (u : correctedFixed L p n) (a b : Index) :
    u.val.val.inv a b ^ (p ^ 8) = u.val.val.inv a b := by
  have hfix := correctedFixed_le_eighth L p n u.property
  have h := congrArg (fun z : rootGenerated L => z.val.inv a b) hfix
  change iterateFrobeniusEquiv L p 8 (u.val.val.inv a b) = u.val.val.inv a b at h
  simpa only [iterateFrobeniusEquiv_def] using h

end Feit.TypeA4PairEighthCoefficientBoundR22
