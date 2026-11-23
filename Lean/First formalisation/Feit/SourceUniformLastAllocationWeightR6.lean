import Feit.SourceUniformSupportFieldR6
import Feit.StaircaseAllocationCoordinateSumR6

/-! The positive-letter scalar weight at the actual last Newton allocation
is the unsigned original same-psi support product. Each supported orbit
occurs once because its chosen subset is a singleton. This identity inserts
no signs and does not evaluate a character or a theta functional. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUniformLastAllocationWeightR6
open StaircaseAllocationCoordinateSumR6 SourceUniformSupportFieldR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteTorusCommonLevelSchurR4 FiniteDualOrbitPowersR3
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open ActualSourceScalarLabelsR5 FiniteDualSupportAdamsR6

theorem prod_pow_last {O A : Type*} [Fintype O] [DecidableEq O] [CommMonoid A]
    (w : O → ℕ) {a : ℕ} (ha : 0 < a) (c : O → A) :
    (∏ o, c o ^ ((lastBudgetChoice w ha).val o).card) = ∏ o, c o := by
  simp only [lastBudgetChoice, Finset.card_singleton, pow_one]

variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)

theorem linear_last_weight (hstable : Stable (scalarFrobenius F L) k lam)
    (c : fixedTorus (scalarFrobenius F L) 1) :
    (∏ o : Support (scalarFrobenius F L) (commonLevel (rank k a)) (rank k a)
        (linearDualLabel F L p ψ k hkp lam a ha hstable),
      (FiniteDualScalarExpressionsR6.orbitWeight L (scalarFrobenius F L) (Nat.card F : ℤ)
        (linear_power F L) (linear_power_conditions F)
        (commonLevel (rank k a)) (commonLevel_pos _) (rank k a) c o.val) ^
      ((lastBudgetChoice
        (supportDegree (scalarFrobenius F L) (commonLevel (rank k a)) (rank k a)
          (linearDualLabel F L p ψ k hkp lam a ha hstable)) ha).val o).card) =
      linearSupportWeight F L p ψ k hkp lam a ha hstable c := by
  exact prod_pow_last _ ha _

theorem unitary_last_weight (hstable : Stable (inverseFrobenius F L) k lam)
    (c : fixedTorus (inverseFrobenius F L) 1) :
    (∏ o : Support (inverseFrobenius F L) (commonLevel (rank k a)) (rank k a)
        (unitaryDualLabel F L p ψ k hkp lam a ha hstable),
      (FiniteDualScalarExpressionsR6.orbitWeight L (inverseFrobenius F L) (-(Nat.card F : ℤ))
        (unitary_power F L) (unitary_power_conditions F)
        (commonLevel (rank k a)) (commonLevel_pos _) (rank k a) c o.val) ^
      ((lastBudgetChoice
        (supportDegree (inverseFrobenius F L) (commonLevel (rank k a)) (rank k a)
          (unitaryDualLabel F L p ψ k hkp lam a ha hstable)) ha).val o).card) =
      unitarySupportWeight F L p ψ k hkp lam a ha hstable c := by
  exact prod_pow_last _ ha _

end Feit.SourceUniformLastAllocationWeightR6
