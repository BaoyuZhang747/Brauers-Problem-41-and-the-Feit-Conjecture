import Feit.MarkedUnitaryOutsideReturnsR6
import Feit.SourceLinearCommonLevelDomainR6
import Feit.SourceScalarDomainReturnPointsR6
import Feit.FullGreenUnitaryDomainR6

/-! The original squared-Frobenius outside factor has the SAME literal
coefficient-domain versus determinant return as the original marked scalar
function. The comparison retains the original psi and embedding e. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedUnitaryOutsideDomainR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ActualSourceScalarLabelsR5 SourceScalarDualOrbitsR5
open QuadraticScalarFrobeniusR6 QuadraticOutsidePairingR6
open QuadraticFiniteFieldTraceOneR2 MarkedQuadraticOutsideLabelsR6
open MarkedUnitaryLeviLinesR6 MarkedUnitaryOutsideReturnsR6 SourceScalarLabelActionR5
open SourceScalarDomainLabelsR6 MatrixPrimaryDomainR6
open FullGreenUnitaryDomainR6

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "l" => MarkedScalarLabelsR6.outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam
local notation "oldOutside" => MarkedScalarLabelsR6.outsideLabels L (inverseFrobenius F L) (commonLevel n) n Lambda lam

theorem outside_domain_iff (sigma : L ≃+* L)
    (c : fixedTorus (inverseFrobenius F L) 1) :
    letI : Algebra K L := embeddingAlgebra F K L e
    letI : IsScalarTower F K L := IsScalarTower.of_algHom e
    letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
    letI : Finite K := finite_extension F K hquad
    FiniteDualGreenDomainR6.linearLabels K L (Units.mapEquiv sigma.toMulEquiv)
      (units_commute_frobenius K L sigma) l
        (outsideDualLabel F K L hquad e p psi n Lambda mu lam hdom) =
      FiniteTorusDeterminantLabelsR5.linearLabels K L l
        (outsideEll F K L hquad e (unitaryPairing F L p psi 1 Nat.one_pos c))
        (outsideDualLabel F K L hquad e p psi n Lambda mu lam hdom) ↔
    scalarLabelDomain (inverseFrobenius F L) (Units.mapEquiv sigma.toMulEquiv)
        (units_commute_inverseFrobenius F L sigma) (commonLevel n) l oldOutside =
      scalarLabelAction F L p psi (inverseFrobenius F L) (-(Nat.card F:ℤ))
        (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) l c oldOutside := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  rw [outsideEll_pairing F K L hquad e p psi c]
  change FiniteDualGreenDomainR6.linearLabels K L (Units.mapEquiv sigma.toMulEquiv)
      (units_commute_frobenius K L sigma) l
      (SourceLinearCommonLevelReturnsR6.ownLevel K L p psi n l
        (MarkedScalarLabelsR6.outsideRank_le L _ _ _ Lambda mu lam hdom)
        (outsideAt F K L hquad e n Lambda lam)) =
    FiniteTorusDeterminantLabelsR5.linearLabels K L l (linearPairing K L p psi 1 Nat.one_pos (outsideScalar F K L hquad e c))
      (SourceLinearCommonLevelReturnsR6.ownLevel K L p psi n l
        (MarkedScalarLabelsR6.outsideRank_le L _ _ _ Lambda mu lam hdom)
        (outsideAt F K L hquad e n Lambda lam)) ↔ _
  rw [SourceLinearCommonLevelDomainR6.ownLevel_domain_return_iff]
  exact (SourceScalarDomainReturnPointsR6.return_iff_of_points L
    (inverseFrobenius F L) (scalarFrobenius K L) (Units.mapEquiv sigma.toMulEquiv)
    (units_commute_inverseFrobenius F L sigma) (units_commute_frobenius K L sigma)
    (commonLevel n) l (commonLevel n) l F K p psi (-(Nat.card F:ℤ)) (Nat.card K:ℤ)
    (unitary_power F L) (linear_power K L) (unitary_cast_zero F L) (linear_cast_zero K L)
    (commonLevel_pos n) (commonLevel_pos n)
    oldOutside (outsideAt F K L hquad e n Lambda lam)
    (outsideAt_points F K L hquad e n Lambda lam).symm c
    (outsideScalar F K L hquad e c) (outsideScalar_val F K L hquad e c).symm).symm

end Feit.MarkedUnitaryOutsideDomainR6
