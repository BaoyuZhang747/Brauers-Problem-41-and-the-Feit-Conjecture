import Feit.MarkedDoubledMiddleProductR6

/-! The literal middle marking commutes with actual divisible-period zero
extension. This identifies its full Schur product in an arbitrary larger
common torus, without an HC or polynomial-comparison premise. -/
noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedCommonMiddleProductR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open MarkedPointPartitionLabelsR6 YoungDiagramRemovableDominoR6

variable (L : Type) [Field L] (phi : MulAut Lˣ) (d D n : ℕ) (hdiv : d∣D)
  [Finite (fixedTorus phi d)] [Finite (fixedTorus phi D)]
  (Lambda mu : YoungDiagram) (lam : ScalarLabels L phi d n)
  (hdom : RemovableDomino Lambda mu)
local instance orbitFintype : Fintype (Orbits (torusAutomorphism phi D).toEquiv) := Fintype.ofFinite _
local notation "f" => MulEquiv.toEquiv (torusAutomorphism phi D)
local notation "j" => DivisorTorusPairingR4.inclusion phi d D hdiv
local notation "P" => SourceScalarCommonLevelPointsR6.pointPartition L phi d D n hdiv lam
local notation "hP" => SourceScalarCommonLevelPointsR6.pointPartition_invariant L phi d D n hdiv lam
local notation "v" => MarkedScalarLabelsR6.middleRank L phi d n Lambda mu lam
local notation "mid" => MarkedScalarLabelsR6.middleLabels L phi d n Lambda mu lam

include hdom in
theorem middle_points :
    points f (SourceScalarCommonLevelPointsR6.labelsAt L phi d D v hdiv mid)=
      middle P Lambda mu := by
  rw [SourceScalarCommonLevelPointsR6.points_labelsAt]
  funext x
  by_cases hx : x∈Set.range j
  · obtain ⟨y,rfl⟩ := hx
    simp only [SourceScalarCommonLevelPointsR6.pointPartition,
      FinitePointPartitionInjectionR6.push_apply j (DivisorTorusPairingR4.inclusion_injective phi d D hdiv),
      MarkedScalarLabelsR6.middle_points, middle,MarkedScalarLabelsR6.torusLabel]
  · rw [SourceScalarCommonLevelPointsR6.pointPartition,
      FinitePointPartitionInjectionR6.push_of_not_mem_range j _ x hx]
    change (⊥:YoungDiagram)=if P x=Lambda then mu else P x
    have hp : P x=⊥ := FinitePointPartitionInjectionR6.push_of_not_mem_range j _ x hx
    rw [hp,if_neg (Ne.symm (MarkedScalarLabelsR6.chosen_ne_bot Lambda mu hdom))]

include hdom in
theorem middle_extend (o : Orbits f) :
    extend f (SourceScalarCommonLevelPointsR6.labelsAt L phi d D v hdiv mid) o=
      descend f (middle P Lambda mu) (middle_invariant P Lambda mu f hP) o := by
  induction o using Quotient.inductionOn with
  | h x => exact congrFun (middle_points L phi d D n hdiv Lambda mu lam hdom) x

variable (R : Type*) [CommRing R] (N : ℕ)
include hdom in
theorem middle_product :
    (∏o : Orbits f, MvPolynomial.rename (fun t : Fin N => (o,t))
      (FiniteJacobiTrudiR3.schur (Fin N) R
        (extend f (SourceScalarCommonLevelPointsR6.labelsAt L phi d D v hdiv mid) o).transpose))=
      MarkedSquareOrbitTensorR6.middleProduct f P hP Lambda mu R N := by
  unfold MarkedSquareOrbitTensorR6.middleProduct
  apply Finset.prod_congr rfl
  intro o _
  rw [middle_extend L phi d D n hdiv Lambda mu lam hdom]

end Feit.MarkedCommonMiddleProductR6
