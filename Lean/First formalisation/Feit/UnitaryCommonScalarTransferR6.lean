import Feit.UnitaryCommonCoordinateTransferR6
import Feit.SourceScalarCommonLevelPointsR6
import Feit.FiniteTorusCommonLevelTowerR6

/-! The actual scalar labels of common-coordinate index transfer are literal
point-function zero extensions across the included finite tori. This joins
the original canonical-label transfer to the same-psi norm tower and retains
the precise Young-diagram transpose used by the genuine Schur index. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.UnitaryCommonScalarTransferR6
open UnitaryCommonSchurLabelsR6 UnitaryCommonCoordinateTransferR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteUnitaryEigenKernelProfilesR3 ActualSourceScalarLabelsR5

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (M N n : ℕ) (hm : n≤M) (hn : n≤N) (hmn : M≤N)

include hmn in
theorem period_dvd : period M∣period N :=
  Nat.mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial hmn)

local notation "phi" => inverseFrobenius F L

theorem scalarLabel_index (i : Index F L M n) :
    ScalarOrbitSchurLabelsR6.ofIndex (permutation F L N) N n
      (indexEquiv F L p psi M N n hm hn i) =
    SourceScalarCommonLevelPointsR6.labelsAt L phi (period M) (period N) n
      (period_dvd M N hmn)
      (ScalarOrbitSchurLabelsR6.ofIndex (permutation F L M) M n i) := by
  apply (SourceScalarDualOrbitsR5.labelsEquiv F L p psi phi (-(Nat.card F:ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (period N) (period_pos N) n).injective
  have hleft := labelEquiv_at F L p psi N n hn (indexEquiv F L p psi M N n hm hn i)
  rw [label_index] at hleft
  rw [← hleft,SourceScalarCommonLevelPointsR6.dual_labelsAt L phi (period M) (period N) n
    (period_dvd M N hmn) _ F p psi (-(Nat.card F:ℤ)) (unitary_power F L)
    (unitary_cast_zero F L) (FiniteDualOrbitPowersR3.unitary_power_conditions F)
    (period_pos M) (period_pos N)
    (fun r hr hrn => (Nat.dvd_factorial hr hrn).trans (factorial_dvd_period M n hm))]
  rw [← labelEquiv_at F L p psi M n hm i]
  exact (FiniteTorusCommonLevelTowerR6.labelsEquiv_tower L phi (-(Nat.card F:ℤ))
    (unitary_power F L) (FiniteDualOrbitPowersR3.unitary_power_conditions F)
    (commonLevel n) (period M) (period N) n (commonLevel_pos n) (period_pos M) (period_pos N)
    (factorial_dvd_period M n hm) (period_dvd M N hmn)
    (fun r hr hrn => Nat.dvd_factorial hr hrn) (labelEquiv F L p psi M n hm i)).symm

theorem points_index (i : Index F L M n) :
    FinitePointPartitionLabelsR6.points (permutation F L N)
      (ScalarOrbitSchurLabelsR6.ofIndex (permutation F L N) N n
        (indexEquiv F L p psi M N n hm hn i)) =
    FinitePointPartitionInjectionR6.push
      (DivisorTorusPairingR4.inclusion phi (period M) (period N) (period_dvd M N hmn))
      (FinitePointPartitionLabelsR6.points (permutation F L M)
        (ScalarOrbitSchurLabelsR6.ofIndex (permutation F L M) M n i)) := by
  rw [scalarLabel_index F L p psi M N n hm hn hmn i]
  exact SourceScalarCommonLevelPointsR6.points_labelsAt L phi (period M) (period N) n
    (period_dvd M N hmn) _

end Feit.UnitaryCommonScalarTransferR6
