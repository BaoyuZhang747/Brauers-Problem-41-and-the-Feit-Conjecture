import Feit.UnitaryCommonScalarTransferR6
import Feit.UnitaryMixedPureCoordinateExpansionR6
import Feit.MarkedLowerDualLabelsR6
import Feit.MarkedDoubledMiddleProductR6
import Feit.PartitionShapeLabelsR3

/-! The actual original middle character's common Schur index retains the
same scalar label, extended from the original factorial torus. The norm
tower and original same-psi label cancellation prove this comparison;
the resulting basis polynomial is the literal middle Schur product.
Rank zero is included. No HC or coefficient comparison is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryMiddleCoordinatesR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteUnitaryEigenKernelProfilesR3 ActualSourceScalarLabelsR5
open UnitaryCommonSchurLabelsR6 BoundedPermutationOrbitsR3
open FinitePointPartitionLabelsR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (N n : ℕ) (hn : n≤N) (Lambda mu : YoungDiagram)
  (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "phi" => inverseFrobenius F L
local notation "d" => commonLevel n
local notation "v" => MarkedScalarLabelsR6.middleRank L phi d n Lambda mu lam
local notation "hv" => MarkedScalarLabelsR6.middleRank_le L phi d n Lambda mu lam hdom
local notation "beta" => MarkedLowerDualLabelsR6.Unitary.middle F L p psi n Lambda mu lam hdom
local notation "mid" => MarkedScalarLabelsR6.middleLabels L phi d n Lambda mu lam
local notation "f" => permutation F L N
local notation "i" => Equiv.symm (labelEquiv F L p psi N v (le_trans hv hn)) beta
local instance originalTorusFinite : Finite (fixedTorus phi d) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L d (commonLevel_pos n)).to_subtype

theorem ofIndex_middle :
    ScalarOrbitSchurLabelsR6.ofIndex f N v i =
      SourceScalarCommonLevelPointsR6.labelsAt L phi d (period N) v
        (factorial_dvd_period N n hn) mid := by
  apply (SourceScalarDualOrbitsR5.labelsEquiv F L p psi phi (-(Nat.card F:ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (period N) (period_pos N) v).injective
  have hi := labelEquiv_at F L p psi N v (le_trans hv hn) i
  rw [Equiv.apply_symm_apply] at hi
  rw [← hi,SourceScalarCommonLevelPointsR6.dual_labelsAt L phi d (period N) v
    (factorial_dvd_period N n hn) mid F p psi (-(Nat.card F:ℤ))
    (unitary_power F L) (unitary_cast_zero F L)
    (FiniteDualOrbitPowersR3.unitary_power_conditions F) (commonLevel_pos n) (period_pos N)
    (fun r hr hrv => Nat.dvd_factorial hr (hrv.trans hv))]
  have hmid := MarkedLowerDualLabelsR6.Unitary.middle_at F L p psi n Lambda mu lam hdom
  change FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L v d
    (commonLevel_pos n) (Nat.factorial_dvd_factorial hv) beta =
      SourceScalarDualOrbitsR5.labelsEquiv F L p psi phi (-(Nat.card F:ℤ))
        (unitary_power F L) (unitary_cast_zero F L) d (commonLevel_pos n) v mid at hmid
  rw [← hmid]
  exact (FiniteTorusCommonLevelTowerR6.labelsEquiv_tower L phi (-(Nat.card F:ℤ))
    (unitary_power F L) (FiniteDualOrbitPowersR3.unitary_power_conditions F)
    (commonLevel v) d (period N) v (commonLevel_pos v) (commonLevel_pos n) (period_pos N)
    (Nat.factorial_dvd_factorial hv) (factorial_dvd_period N n hn)
    (fun r hr hrv => Nat.dvd_factorial hr hrv) beta).symm

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)

theorem basis_middle :
    (UnitaryCommonCharacterCoordinatesR6.basis F L h hb ht N v i).val =
      ∏o : Orbits f, MvPolynomial.rename (fun j : Fin N => (o,j))
        (FiniteJacobiTrudiR3.schur (Fin N) ℂ
          (extend f (SourceScalarCommonLevelPointsR6.labelsAt L phi d (period N) v
            (factorial_dvd_period N n hn) mid) o).transpose) := by
  rw [← ofIndex_middle F L p psi N n hn Lambda mu lam hdom]
  rw [UnitaryCommonCharacterCoordinatesR6.basis,MultialphabetSchurBasisR6.basis_val]
  apply Finset.prod_congr rfl
  intro o _
  rw [ScalarOrbitSchurLabelsR6.extend_ofIndex,YoungDiagram.transpose_transpose]
  rw [PartitionShapeLabelsR3.jacobiTrudi_eq_schur]

end Feit.MarkedUnitaryMiddleCoordinatesR6
