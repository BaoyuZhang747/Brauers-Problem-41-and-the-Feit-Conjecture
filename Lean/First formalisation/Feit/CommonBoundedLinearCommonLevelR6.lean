import Feit.CommonBoundedTorusPowersR6
import Feit.CommonBoundedLinearNumeratorR6
import Feit.MarkedLowerDualLabelsR6

/-! The common-bound original GL numerator is independent of the factorial
torus level after the proved norm equivalence. Its actual marked outside
and middle instances use the original psi at the original ambient n!.
No family equality, Fourier compatibility, or character value is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CommonBoundedLinearCommonLevelR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusCommonLevelLabelsR3 FiniteTorusCommonLevelOrbitsR3
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteFrobeniusPowerTransformR3 FiniteDualOrbitPowersR3

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (N r : ℕ) (hr : r≤N) (M : ℕ) (hM : 0<M)

def expressionAt (lam : LinearLabelsAt F L r M hM) :
    MvPolynomial (LinearOrbits F L N × Fin N) ℂ := by
  letI : Finite (fixedTorus (scalarFrobenius F L) M) :=
    (linear_finite_periodic F L M hM).to_subtype
  exact CommonBoundedTorusPowersR6.product L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    (linear_power_conditions F) (fun d hd => (linear_finite_periodic F L d hd).to_subtype)
    N r hr M hM YoungDiagram.transpose lam

theorem expressionAt_labelsEquiv (hdiv : commonLevel r∣M) (lam : LinearLabels F L r) :
    expressionAt F L N r hr M hM (linearLabelsEquiv F L r M hM hdiv lam) =
      CommonBoundedLinearNumeratorR6.expression F L N r hr lam := by
  letI : Finite (fixedTorus (scalarFrobenius F L) M) :=
    (linear_finite_periodic F L M hM).to_subtype
  exact CommonBoundedTorusPowersR6.product_labelsEquiv
    L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    (linear_power_conditions F) (fun d hd => (linear_finite_periodic F L d hd).to_subtype)
    N r hr (commonLevel r) M (commonLevel_pos r) hM hdiv
    (fun d hd hdr => Nat.dvd_factorial hd hdr) YoungDiagram.transpose lam

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram)
  (lam : ActualSourceScalarLabelsR5.LinearScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "ell" => MarkedScalarLabelsR6.outsideRank L (scalarFrobenius F L)
  (commonLevel n) n Lambda lam
local notation "mid" => MarkedScalarLabelsR6.middleRank L (scalarFrobenius F L)
  (commonLevel n) n Lambda mu lam
local notation "hell" => MarkedScalarLabelsR6.outsideRank_le L (scalarFrobenius F L)
  (commonLevel n) n Lambda mu lam hdom
local notation "hmid" => MarkedScalarLabelsR6.middleRank_le L (scalarFrobenius F L)
  (commonLevel n) n Lambda mu lam hdom

theorem outside_expression_original_level :
    expressionAt F L n ell hell (commonLevel n) (commonLevel_pos n)
      (MarkedLowerDualLabelsR6.Linear.outsideAt F L p psi n Lambda lam) =
      CommonBoundedLinearNumeratorR6.expression F L n ell hell
        (MarkedLowerDualLabelsR6.Linear.outside F L p psi n Lambda mu lam hdom) := by
  rw [← MarkedLowerDualLabelsR6.Linear.outside_at F L p psi n Lambda mu lam hdom]
  exact expressionAt_labelsEquiv F L n ell hell (commonLevel n) (commonLevel_pos n)
    (Nat.factorial_dvd_factorial hell) _

theorem middle_expression_original_level :
    expressionAt F L n mid hmid (commonLevel n) (commonLevel_pos n)
      (MarkedLowerDualLabelsR6.Linear.middleAt F L p psi n Lambda mu lam) =
      CommonBoundedLinearNumeratorR6.expression F L n mid hmid
        (MarkedLowerDualLabelsR6.Linear.middle F L p psi n Lambda mu lam hdom) := by
  rw [← MarkedLowerDualLabelsR6.Linear.middle_at F L p psi n Lambda mu lam hdom]
  exact expressionAt_labelsEquiv F L n mid hmid (commonLevel n) (commonLevel_pos n)
    (Nat.factorial_dvd_factorial hmid) _

end Feit.CommonBoundedLinearCommonLevelR6
