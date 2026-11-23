import Feit.QuadraticScalarFrobeniusR6
import Feit.SourceSquaredTorusPairingR6
import Feit.FiniteTorusCommonLevelLabelsR3
import Feit.ActualSourceScalarLabelsR5

/-! The actual marked unitary outside label is a general-linear label over
the fixed quadratic field K. Its source scalar points are unchanged, its
duality uses the original psi, and its own factorial level is obtained by
the already proved torus norm equivalence. No free label bijection or
Harish--Chandra comparison is used. The middle rank may be zero. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedQuadraticOutsideLabelsR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open SourceScalarDualOrbitsR5 QuadraticScalarFrobeniusR6
open QuadraticFiniteFieldTraceOneR2 ActualSourceScalarLabelsR5

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

instance squareFinite (n : ℕ) : Finite (fixedTorus ((inverseFrobenius F L)^2) (commonLevel n)) := by
  letI : Finite (fixedTorus (inverseFrobenius F L) (2*commonLevel n)) :=
    (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _
      (Nat.mul_pos (by decide) (commonLevel_pos n))).to_subtype
  exact Finite.of_injective (SourceSquaredTorusPairingR6.squareEquiv (inverseFrobenius F L)
    (commonLevel n)) (SourceSquaredTorusPairingR6.squareEquiv (inverseFrobenius F L)
      (commonLevel n)).injective

instance quadraticFiniteTorus (n : ℕ) :
    Finite (fixedTorus (frobenius F K L hquad e) (commonLevel n)) := by
  rw [← square_eq F K L hquad e]
  exact squareFinite F L n

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p) (n : ℕ)
  (Λ μ : YoungDiagram) (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Λ μ)
  (lam : UnitaryScalarLabels F L n)

local notation "ell" => MarkedScalarLabelsR6.outsideRank L (inverseFrobenius F L)
  (commonLevel n) n Λ lam

def outsideAt : ScalarLabels L (frobenius F K L hquad e) (commonLevel n) ell :=
  QuadraticScalarFrobeniusR6.outsideLabels F K L hquad e (commonLevel n) n Λ lam

theorem outsideAt_points :
    ScalarLabelPointExtensionR6.pointLabel L (frobenius F K L hquad e) (commonLevel n) ell
      (outsideAt F K L hquad e n Λ lam)=
    ScalarLabelPointExtensionR6.pointLabel L (inverseFrobenius F L) (commonLevel n) ell
      (MarkedScalarLabelsR6.outsideLabels L (inverseFrobenius F L) (commonLevel n) n Λ lam) :=
  QuadraticScalarFrobeniusR6.outside_full_points F K L hquad e (commonLevel n) n Λ lam

def outsideDualAt : Labels (frobenius F K L hquad e) (commonLevel n) ℂ ell := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  exact labelsEquiv K L p ψ (scalarFrobenius K L) (Nat.card K:ℤ)
    (linear_power K L) (linear_cast_zero K L) (commonLevel n) (commonLevel_pos n) ell
    (outsideAt F K L hquad e n Λ lam)

include hdom in
theorem outsideLevel_dvd : commonLevel ell ∣ commonLevel n :=
  Nat.factorial_dvd_factorial (MarkedScalarLabelsR6.outsideRank_le L
    (inverseFrobenius F L) (commonLevel n) n Λ μ lam hdom)

def outsideDualLabel (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Λ μ) :
    Labels (frobenius F K L hquad e) (commonLevel ell) ℂ ell := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  exact (FiniteTorusCommonLevelLabelsR3.linearLabelsEquiv K L ell (commonLevel n)
    (commonLevel_pos n) (outsideLevel_dvd F L n Λ μ hdom lam)).symm
    (outsideDualAt F K L hquad e p ψ n Λ lam)

theorem outsideDualLabel_at :
    letI : Algebra K L := embeddingAlgebra F K L e
    letI : IsScalarTower F K L := IsScalarTower.of_algHom e
    letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
    letI : Finite K := finite_extension F K hquad
    FiniteTorusCommonLevelLabelsR3.linearLabelsEquiv K L ell (commonLevel n)
      (commonLevel_pos n) (outsideLevel_dvd F L n Λ μ hdom lam)
      (outsideDualLabel F K L hquad e p ψ n Λ μ lam hdom)=
        outsideDualAt F K L hquad e p ψ n Λ lam := by
  unfold outsideDualLabel
  exact Equiv.apply_symm_apply _ _

end Feit.MarkedQuadraticOutsideLabelsR6
