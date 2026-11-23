import Feit.CommonBoundedLinearFourierR6
import Feit.FiniteDualOrbitPowersR3

/-! The original lower-rank dual characters supply actual Fourier powers
in a larger common scalar alphabet. Their original required-degree cutoff
and minimal norm-descended characters are retained exactly. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CommonBoundedLinearDualPowersR6
open MvPolynomial FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteTorusDualLabelsR3 FiniteTorusCharacterFourierR3 FiniteDualOrbitPowersR3
open CommonBoundedLinearEvaluationStabilityR6 CommonBoundedLinearFourierR6

variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (N r : ℕ) (hr : r ≤ N)

abbrev degree (o : LinearDualOrbits F L r) : ℕ :=
  FiniteTorusDualLabelsR3.degree (scalarFrobenius F L) (commonLevel r) ℂ r o

def minimal (o : LinearDualOrbits F L r) :
    fixedTorus (scalarFrobenius F L) (degree F L r o) →* ℂˣ :=
  FiniteTorusMinimalCharacterR3.minimalCharacter L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using FiniteFrobeniusPowerTransformR3.linear_apply F L x)
    (linear_power_conditions F) (commonLevel r) (commonLevel_pos r) r o

def power (o : LinearDualOrbits F L r) (j : ℕ) :
    MvPolynomial (LinearOrbits F L N × Fin N) ℂ :=
  if hj : 0 < j ∧ degree F L r o * j ≤ r then
    letI : Finite (fixedTorus (scalarFrobenius F L) (degree F L r o * j)) :=
      (linear_finite_periodic F L _
        (Nat.mul_pos (degree_bounds (scalarFrobenius F L) (commonLevel r) ℂ r o).1 hj.1)).to_subtype
    letI : Fintype (fixedTorus (scalarFrobenius F L) (degree F L r o * j)) := Fintype.ofFinite _
    fourierPower (scalarFrobenius F L) N _
      (Nat.mul_pos (degree_bounds (scalarFrobenius F L) (commonLevel r) ℂ r o).1 hj.1)
      (hj.2.trans hr) (FiniteTorusNormR3.inflate (scalarFrobenius F L) _ j (minimal F L r o))
  else 0

theorem power_weighted (o : LinearDualOrbits F L r) (j : ℕ) :
    (power F L N r hr o j).IsWeightedHomogeneous
      (FiniteGreenAlphabetR3.weight (linearDegree F L (n := N)) N) (degree F L r o * j) := by
  unfold power
  split
  next hj =>
    letI : Finite (fixedTorus (scalarFrobenius F L) (degree F L r o * j)) :=
      (linear_finite_periodic F L _
        (Nat.mul_pos (degree_bounds (scalarFrobenius F L) (commonLevel r) ℂ r o).1 hj.1)).to_subtype
    letI : Fintype (fixedTorus (scalarFrobenius F L) (degree F L r o * j)) := Fintype.ofFinite _
    exact TorusFourierWeightedR3.fourierPower_weighted _ _ _ _ _ _
  · exact (weightedHomogeneousSubmodule ℂ _ _).zero_mem

theorem power_rename (o : LinearDualOrbits F L r) (j : ℕ)
    (s : ∀ _ : LinearOrbits F L N, Equiv.Perm (Fin N)) :
    rename (FiniteGreenAlphabetR3.alphabetPermutation N s) (power F L N r hr o j) =
      power F L N r hr o j := by
  unfold power
  split
  next hj =>
    letI : Finite (fixedTorus (scalarFrobenius F L) (degree F L r o * j)) :=
      (linear_finite_periodic F L _
        (Nat.mul_pos (degree_bounds (scalarFrobenius F L) (commonLevel r) ℂ r o).1 hj.1)).to_subtype
    letI : Fintype (fixedTorus (scalarFrobenius F L) (degree F L r o * j)) := Fintype.ofFinite _
    exact TorusFourierWeightedR3.rename_fourierPower _ _ _ _ _ s _
  · exact map_zero _

theorem power_truncate (o : LinearDualOrbits F L r) (j : ℕ) :
    truncatePolynomial F L N r hr (power F L N r hr o j) = linearPower F L r o j := by
  unfold power linearPower FiniteDualOrbitPowersR3.power
  split_ifs with hj
  · letI : Finite (fixedTorus (scalarFrobenius F L) (degree F L r o * j)) :=
      (linear_finite_periodic F L _
        (Nat.mul_pos (degree_bounds (scalarFrobenius F L) (commonLevel r) ℂ r o).1 hj.1)).to_subtype
    letI : Fintype (fixedTorus (scalarFrobenius F L) (degree F L r o * j)) := Fintype.ofFinite _
    exact truncate_fourierPower F L N r hr _
      (Nat.mul_pos (degree_bounds (scalarFrobenius F L) (commonLevel r) ℂ r o).1 hj.1) hj.2 _
  · exact map_zero _

end Feit.CommonBoundedLinearDualPowersR6
