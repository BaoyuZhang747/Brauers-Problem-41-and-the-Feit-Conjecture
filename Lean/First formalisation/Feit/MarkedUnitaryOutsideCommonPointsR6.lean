import Feit.UnitaryPureHCLabelsR6
import Feit.SourceScalarCommonLevelFullPointsR6
import Feit.FiniteTorusCommonLevelTowerR6

/-! The same original marked quadratic outside label, inflated from its own
rank to the pure auxiliary period and then to the original common period,
has exactly the original marked scalar points. Both norm maps and the
original psi/embedding are retained. No HC or label comparison premise. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.MarkedUnitaryOutsideCommonPointsR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open SourceScalarDualOrbitsR5 QuadraticScalarFrobeniusR6 QuadraticFiniteFieldTraceOneR2
open ActualSourceScalarLabelsR5 UnitaryPureHCLabelsR6 MarkedScalarLabelsR6

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "l" => outsideRank L (inverseFrobenius F L) (commonLevel n) n Lambda lam
local notation "D" => level l
local notation "M" => commonLevel n
local notation "qphi" => frobenius F K L hquad e
local notation "alpha" => MarkedQuadraticOutsideLabelsR6.outsideDualLabel F K L hquad e p psi n Lambda mu lam hdom

local instance quadraticFinite (r : ℕ) : Finite (fixedTorus qphi (commonLevel r)) :=
  MarkedQuadraticOutsideLabelsR6.quadraticFiniteTorus F K L hquad e r

local instance pureQuadraticFinite : Finite (fixedTorus qphi D) :=
  MarkedQuadraticOutsideLabelsR6.quadraticFiniteTorus F K L hquad e (2*l)

local instance pureSquareFinite : Finite (fixedTorus ((inverseFrobenius F L)^2) D) :=
  MarkedQuadraticOutsideLabelsR6.squareFinite F L (2*l)

include hdom in
theorem pureRank_le : 2*l≤n := by
  have hr := rank_balance L (inverseFrobenius F L) M n Lambda mu lam hdom
  omega

def quadraticScalar : ScalarLabels L qphi D l := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  letI : Finite (fixedTorus (scalarFrobenius K L) D) :=
    (FiniteScalarFrobeniusOrbitsR3.linear_finite_periodic K L D (commonLevel_pos (2*l))).to_subtype
  exact (labelsEquiv K L p psi (scalarFrobenius K L) (Nat.card K:ℤ)
    (linear_power K L) (linear_cast_zero K L) D (commonLevel_pos (2*l)) l).symm
    (lowerAt F K L hquad e l alpha)

theorem quadraticScalar_at_original :
    SourceScalarCommonLevelPointsR6.labelsAt L qphi D M l
      (Nat.factorial_dvd_factorial (pureRank_le F L n Lambda mu lam hdom))
      (quadraticScalar F K L hquad e p psi n Lambda mu lam hdom) =
    MarkedQuadraticOutsideLabelsR6.outsideAt F K L hquad e n Lambda lam := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  letI : Finite (fixedTorus (scalarFrobenius K L) D) :=
    (FiniteScalarFrobeniusOrbitsR3.linear_finite_periodic K L D (commonLevel_pos (2*l))).to_subtype
  letI : Finite (fixedTorus (scalarFrobenius K L) M) :=
    (FiniteScalarFrobeniusOrbitsR3.linear_finite_periodic K L M (commonLevel_pos n)).to_subtype
  apply (labelsEquiv K L p psi (scalarFrobenius K L) (Nat.card K:ℤ)
    (linear_power K L) (linear_cast_zero K L) M (commonLevel_pos n) l).injective
  refine (SourceScalarCommonLevelPointsR6.dual_labelsAt L qphi D M l
    (Nat.factorial_dvd_factorial (pureRank_le F L n Lambda mu lam hdom))
    (quadraticScalar F K L hquad e p psi n Lambda mu lam hdom) K p psi
    (Nat.card K:ℤ) (linear_power K L) (linear_cast_zero K L)
    (FiniteDualOrbitPowersR3.linear_power_conditions K) (commonLevel_pos (2*l)) (commonLevel_pos n)
    (fun r hr hrle => Nat.dvd_factorial hr (by omega))).trans ?_
  change FiniteTorusCommonLevelLabelsR3.labelsEquiv L (scalarFrobenius K L) (Nat.card K:ℤ)
    (linear_power K L) (FiniteDualOrbitPowersR3.linear_power_conditions K) D M l
    (commonLevel_pos (2*l)) (commonLevel_pos n)
    (Nat.factorial_dvd_factorial (pureRank_le F L n Lambda mu lam hdom)) _
    ((labelsEquiv K L p psi (scalarFrobenius K L) (Nat.card K:ℤ)
      (linear_power K L) (linear_cast_zero K L) D (commonLevel_pos (2*l)) l)
      ((labelsEquiv K L p psi (scalarFrobenius K L) (Nat.card K:ℤ)
        (linear_power K L) (linear_cast_zero K L) D (commonLevel_pos (2*l)) l).symm
        (lowerAt F K L hquad e l alpha))) = _
  rw [Equiv.apply_symm_apply]
  exact (FiniteTorusCommonLevelTowerR6.labelsEquiv_tower L (scalarFrobenius K L)
    (Nat.card K:ℤ) (linear_power K L) (FiniteDualOrbitPowersR3.linear_power_conditions K)
    (commonLevel l) D M l (commonLevel_pos l) (commonLevel_pos (2*l)) (commonLevel_pos n)
    (Nat.factorial_dvd_factorial (by omega))
    (Nat.factorial_dvd_factorial (pureRank_le F L n Lambda mu lam hdom))
    (fun r hr hrle => Nat.dvd_factorial hr hrle) alpha).trans
      (MarkedQuadraticOutsideLabelsR6.outsideDualLabel_at F K L hquad e p psi n Lambda mu hdom lam)

theorem lowerScalar_full_points :
    ScalarLabelPointExtensionR6.pointLabel L ((inverseFrobenius F L)^2) D l
      (lowerScalar F K L hquad e p psi l alpha) =
    ScalarLabelPointExtensionR6.pointLabel L (inverseFrobenius F L) M l
      (MarkedScalarLabelsR6.outsideLabels L (inverseFrobenius F L) M n Lambda lam) := by
  change ScalarLabelPointExtensionR6.pointLabel L ((inverseFrobenius F L)^2) D l
    (transportLabels qphi _ (square_eq F K L hquad e).symm D l
      (quadraticScalar F K L hquad e p psi n Lambda mu lam hdom)) = _
  rw [transportLabels_point]
  rw [← SourceScalarCommonLevelFullPointsR6.pointLabel_labelsAt L qphi D M l
    (Nat.factorial_dvd_factorial (pureRank_le F L n Lambda mu lam hdom))
    (quadraticScalar F K L hquad e p psi n Lambda mu lam hdom)]
  rw [quadraticScalar_at_original]
  exact MarkedQuadraticOutsideLabelsR6.outsideAt_points F K L hquad e n Lambda lam

end Feit.MarkedUnitaryOutsideCommonPointsR6
