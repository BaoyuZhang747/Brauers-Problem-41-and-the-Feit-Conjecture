import Feit.MarkedScalarLabelsR6
import Feit.ActualSourceScalarLabelsR5
import Feit.FiniteTorusCommonLevelLabelsR3

/-! The actual marked lower labels at their own factorial levels. Pair first
using the ORIGINAL psi at n!, then transport along the proved norm equivalence.
No new choice of convention or supplied label comparison is introduced. -/

noncomputable section
namespace Feit.MarkedLowerDualLabelsR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open SourceScalarDualOrbitsR5 ActualSourceScalarLabelsR5

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram)

namespace Linear
variable (lam : LinearScalarLabels F L n)
local notation "ell" => MarkedScalarLabelsR6.outsideRank L (scalarFrobenius F L)
  (commonLevel n) n Lambda lam
local notation "mid" => MarkedScalarLabelsR6.middleRank L (scalarFrobenius F L)
  (commonLevel n) n Lambda mu lam

def outsideAt : Labels (scalarFrobenius F L) (commonLevel n) ℂ ell :=
  labelsEquiv F L p psi (scalarFrobenius F L) (Nat.card F:ℤ)
    (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) ell
    (MarkedScalarLabelsR6.outsideLabels L (scalarFrobenius F L) (commonLevel n) n Lambda lam)

def middleAt : Labels (scalarFrobenius F L) (commonLevel n) ℂ mid :=
  labelsEquiv F L p psi (scalarFrobenius F L) (Nat.card F:ℤ)
    (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) mid
    (MarkedScalarLabelsR6.middleLabels L (scalarFrobenius F L) (commonLevel n) n Lambda mu lam)

variable (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

def outside : LinearLabels F L ell :=
  (FiniteTorusCommonLevelLabelsR3.linearLabelsEquiv F L ell (commonLevel n)
    (commonLevel_pos n) (Nat.factorial_dvd_factorial
      (MarkedScalarLabelsR6.outsideRank_le L (scalarFrobenius F L)
        (commonLevel n) n Lambda mu lam hdom))).symm
    (outsideAt F L p psi n Lambda lam)

def middle : LinearLabels F L mid :=
  (FiniteTorusCommonLevelLabelsR3.linearLabelsEquiv F L mid (commonLevel n)
    (commonLevel_pos n) (Nat.factorial_dvd_factorial
      (MarkedScalarLabelsR6.middleRank_le L (scalarFrobenius F L)
        (commonLevel n) n Lambda mu lam hdom))).symm
    (middleAt F L p psi n Lambda mu lam)

theorem outside_at :
    FiniteTorusCommonLevelLabelsR3.linearLabelsEquiv F L ell (commonLevel n)
      (commonLevel_pos n) (Nat.factorial_dvd_factorial
        (MarkedScalarLabelsR6.outsideRank_le L (scalarFrobenius F L)
          (commonLevel n) n Lambda mu lam hdom))
      (outside F L p psi n Lambda mu lam hdom)=outsideAt F L p psi n Lambda lam := by
  exact Equiv.apply_symm_apply _ _

theorem middle_at :
    FiniteTorusCommonLevelLabelsR3.linearLabelsEquiv F L mid (commonLevel n)
      (commonLevel_pos n) (Nat.factorial_dvd_factorial
        (MarkedScalarLabelsR6.middleRank_le L (scalarFrobenius F L)
          (commonLevel n) n Lambda mu lam hdom))
      (middle F L p psi n Lambda mu lam hdom)=middleAt F L p psi n Lambda mu lam := by
  exact Equiv.apply_symm_apply _ _
end Linear

namespace Unitary
variable (lam : UnitaryScalarLabels F L n)
local notation "mid" => MarkedScalarLabelsR6.middleRank L (inverseFrobenius F L)
  (commonLevel n) n Lambda mu lam

def middleAt : Labels (inverseFrobenius F L) (commonLevel n) ℂ mid :=
  labelsEquiv F L p psi (inverseFrobenius F L) (-(Nat.card F:ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) mid
    (MarkedScalarLabelsR6.middleLabels L (inverseFrobenius F L) (commonLevel n) n Lambda mu lam)

variable (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

def middle : UnitaryLabels F L mid :=
  (FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L mid (commonLevel n)
    (commonLevel_pos n) (Nat.factorial_dvd_factorial
      (MarkedScalarLabelsR6.middleRank_le L (inverseFrobenius F L)
        (commonLevel n) n Lambda mu lam hdom))).symm
    (middleAt F L p psi n Lambda mu lam)

theorem middle_at :
    FiniteTorusCommonLevelLabelsR3.unitaryLabelsEquiv F L mid (commonLevel n)
      (commonLevel_pos n) (Nat.factorial_dvd_factorial
        (MarkedScalarLabelsR6.middleRank_le L (inverseFrobenius F L)
          (commonLevel n) n Lambda mu lam hdom))
      (middle F L p psi n Lambda mu lam hdom)=middleAt F L p psi n Lambda mu lam := by
  exact Equiv.apply_symm_apply _ _
end Unitary
end Feit.MarkedLowerDualLabelsR6
