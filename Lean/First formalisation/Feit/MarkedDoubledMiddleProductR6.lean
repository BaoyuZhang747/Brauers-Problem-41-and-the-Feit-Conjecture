import Feit.MarkedDoubledTorusFoldR6
import Feit.SourceScalarCommonLevelPointsR6

/-! The original middle scalar label, extended into the actual doubled
torus, gives exactly the middle Schur product of the marked fold. Together
with the genuine squared-orbit outside vector this recovers the full
marked polynomial with arbitrary middle rank. No HC identity is used. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedDoubledMiddleProductR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open MarkedPointPartitionLabelsR6 YoungDiagramRemovableDominoR6

variable (L : Type) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)] [Finite (fixedTorus (phi^2) d)]
  [Finite (fixedTorus phi (2*d))]
local instance orbitFintype : Fintype (Orbits (torusAutomorphism phi (2*d)).toEquiv) := Fintype.ofFinite _
local notation "f" => MulEquiv.toEquiv (torusAutomorphism phi (2*d))

theorem common_pointPartition (lam : ScalarLabels L phi d n) :
    SourceScalarCommonLevelPointsR6.pointPartition L phi d (2*d) n (dvd_mul_left _ _) lam=
      MarkedDoubledTorusFoldR6.pointPartition L phi d n lam := by
  unfold SourceScalarCommonLevelPointsR6.pointPartition MarkedDoubledTorusFoldR6.pointPartition
    MarkedScalarLabelsR6.torusLabel
  congr 1

variable (Lambda mu : YoungDiagram) (lam : ScalarLabels L phi d n)
  (hdom : RemovableDomino Lambda mu)
local notation "P" => MarkedDoubledTorusFoldR6.pointPartition L phi d n lam
local notation "hP" => MarkedDoubledTorusFoldR6.pointPartition_invariant L phi d n lam
local notation "v" => MarkedScalarLabelsR6.middleRank L phi d n Lambda mu lam
local notation "mid" => MarkedScalarLabelsR6.middleLabels L phi d n Lambda mu lam

include hdom in
theorem middle_pointPartition :
    MarkedDoubledTorusFoldR6.pointPartition L phi d v mid=middle P Lambda mu := by
  funext x
  rw [MarkedDoubledTorusFoldR6.pointPartition_value,
    MarkedScalarLabelsR6.middle_full_points L phi d n Lambda mu lam hdom]
  simp only [middle,MarkedDoubledTorusFoldR6.pointPartition_value]

include hdom in
theorem middle_points :
    points f (SourceScalarCommonLevelPointsR6.labelsAt L phi d (2*d) v (dvd_mul_left _ _) mid)=
      middle P Lambda mu := by
  rw [SourceScalarCommonLevelPointsR6.points_labelsAt,common_pointPartition]
  exact middle_pointPartition L phi d n Lambda mu lam hdom

include hdom in
theorem middle_extend (o : Orbits f) :
    extend f (SourceScalarCommonLevelPointsR6.labelsAt L phi d (2*d) v (dvd_mul_left _ _) mid) o=
      descend f (middle P Lambda mu) (middle_invariant P Lambda mu f hP) o := by
  induction o using Quotient.inductionOn with
  | h x => exact congrFun (middle_points L phi d n Lambda mu lam hdom) x

variable (R : Type*) [CommRing R] [Algebra ℚ R] (N : ℕ)

include hdom in
theorem middle_product :
    (∏o : Orbits f, MvPolynomial.rename (fun j : Fin N => (o,j))
      (FiniteJacobiTrudiR3.schur (Fin N) R
        (extend f (SourceScalarCommonLevelPointsR6.labelsAt L phi d (2*d) v
          (dvd_mul_left _ _) mid) o).transpose))=
        MarkedSquareOrbitTensorR6.middleProduct f P hP Lambda mu R N := by
  unfold MarkedSquareOrbitTensorR6.middleProduct
  apply Finset.prod_congr rfl
  intro o _
  rw [middle_extend L phi d n Lambda mu lam hdom]

include hdom in
theorem fold_middle_product :
    (SourceSquareOrbitLabelsR6.vector L phi d (MarkedScalarLabelsR6.outsideRank L phi d n Lambda lam)
      (MarkedSquaredScalarLabelsR6.outsideLabels L phi d n Lambda lam) R N).val *
      (∏o : Orbits f, MvPolynomial.rename (fun j : Fin N => (o,j))
        (FiniteJacobiTrudiR3.schur (Fin N) R
          (extend f (SourceScalarCommonLevelPointsR6.labelsAt L phi d (2*d) v
            (dvd_mul_left _ _) mid) o).transpose))=
        MarkedSquareOrbitTensorR6.foldedProduct f P hP Lambda mu R N := by
  rw [middle_product L phi d n Lambda mu lam hdom R N,
    SourceSquareOrbitLabelsR6.vector_val,
    MarkedDoubledTorusFoldR6.outside_orbitPartition L phi d n lam Lambda mu hdom]
  rfl

end Feit.MarkedDoubledMiddleProductR6
