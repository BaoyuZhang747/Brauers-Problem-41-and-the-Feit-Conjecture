import Feit.MarkedUnitaryOutsideCommonPointsR6
import Feit.SourceSquareOrbitFullPointsR6
import Feit.UnitaryCommonFoldPolynomialR6
import Feit.MarkedSquareOrbitTensorR6

/-! The literal common fold of the original marked quadratic outside label
is the marked outside polynomial on the same larger torus. Same psi/e,
actual torus inclusions and original n-label retained; middle unrestricted. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.MarkedUnitaryOutsideFoldPointsR6
open FiniteTorusCharacterFourierR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteTorusDualLabelsR3 ActualSourceScalarLabelsR5
open MarkedScalarLabelsR6 UnitaryCommonSchurLabelsR6
open FinitePointPartitionLabelsR6 BoundedPermutationOrbitsR3

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (N n : ℕ) (hn : n≤N) (Lambda mu : YoungDiagram) (lam : UnitaryScalarLabels F L n)
  (hdom : YoungDiagramRemovableDominoR6.RemovableDomino Lambda mu)

local notation "phi" => inverseFrobenius F L
local notation "l" => outsideRank L phi (commonLevel n) n Lambda lam
local notation "hl" => le_trans (MarkedUnitaryOutsideCommonPointsR6.pureRank_le F L n Lambda mu lam hdom) hn
local notation "alpha" => MarkedQuadraticOutsideLabelsR6.outsideDualLabel F K L hquad e p psi n Lambda mu lam hdom
local notation "P" => SourceScalarCommonLevelPointsR6.pointPartition L phi (commonLevel n)
  (period N) n (factorial_dvd_period N n hn) lam
local notation "hP" => SourceScalarCommonLevelPointsR6.pointPartition_invariant L phi (commonLevel n)
  (period N) n (factorial_dvd_period N n hn) lam
local notation "f" => permutation F L N
local instance oldFinite : Finite (fixedTorus phi (commonLevel n)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _ (commonLevel_pos n)).to_subtype
local instance squareFinite : Finite (fixedTorus (phi^2) (UnitaryPureHCLabelsR6.level l)) :=
  MarkedQuadraticOutsideLabelsR6.squareFinite F L (2*l)
local instance pureTorusFinite : Finite (fixedTorus phi (2*UnitaryPureHCLabelsR6.level l)) :=
  (FiniteScalarFrobeniusOrbitsR3.unitary_finite_periodic F L _
    (Nat.mul_pos (by decide) (commonLevel_pos (2*l)))).to_subtype
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _

theorem includedLowerPoints_original :
    UnitaryCommonFoldPolynomialR6.includedLowerPoints F K L hquad e p psi l N hl alpha =
      MarkedPointPartitionLabelsR6.outside P Lambda := by
  funext x
  refine (SourceSquareOrbitFullPointsR6.included_value L phi (UnitaryPureHCLabelsR6.level l) l
    (UnitaryPureHCLabelsR6.lowerScalar F K L hquad e p psi l alpha) (period N)
    (UnitaryCommonScalarTransferR6.period_dvd (2*l) N hl) x).trans ?_
  rw [
    MarkedUnitaryOutsideCommonPointsR6.lowerScalar_full_points F K L hquad e p psi n Lambda mu lam hdom,
    MarkedScalarLabelsR6.outside_full_points L phi (commonLevel n) n Lambda mu lam hdom]
  simp only [MarkedPointPartitionLabelsR6.outside,
    SourceScalarCommonLevelFullPointsR6.pointPartition_value]

theorem foldPolynomial_original :
    UnitaryCommonFoldPolynomialR6.foldPolynomial F K L hquad e p psi l N hl alpha =
      MarkedSquareOrbitTensorR6.outsideProduct f P hP Lambda ℂ N := by
  unfold UnitaryCommonFoldPolynomialR6.foldPolynomial
  have he :
      descend (f^2) (UnitaryCommonFoldPolynomialR6.includedLowerPoints F K L hquad e p psi l N hl alpha)
        (UnitaryCommonFoldPolynomialR6.includedLowerPoints_square F K L hquad e p psi l N hl alpha) =
      descend (f^2) (MarkedPointPartitionLabelsR6.outside P Lambda)
        (MarkedPointPartitionLabelsR6.outside_square_invariant P Lambda f hP) := by
    funext o
    induction o using Quotient.inductionOn with
    | h x => exact congrFun (includedLowerPoints_original F K L hquad e p psi N n hn Lambda mu lam hdom) x
  exact congrArg (fun A => SquareOrbitPolynomialR6.polynomial f A ℂ N) he

end Feit.MarkedUnitaryOutsideFoldPointsR6
