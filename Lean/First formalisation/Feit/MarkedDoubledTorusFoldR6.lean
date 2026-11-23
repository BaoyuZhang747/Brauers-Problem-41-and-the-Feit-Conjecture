import Feit.MarkedPureSquareOrbitR6
import Feit.SourceSquareOrbitLabelsR6
import Feit.MarkedSquaredScalarLabelsR6

/-! The original marked scalar label on its actual doubled-period torus.
The upper point partition is its literal zero extension. Its rank remains
the original rank, and the actual squared outside label becomes exactly
the marked one-box point function. With middle rank zero the genuine pure
fold is the marked polynomial, with no HC or coefficient premise. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.MarkedDoubledTorusFoldR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FinitePointPartitionLabelsR6 MarkedPointPartitionLabelsR6
open BoundedPermutationOrbitsR3 YoungDiagramRemovableDominoR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)] [Finite (fixedTorus (phi^2) d)]
  [Finite (fixedTorus phi (2*d))]
local instance oldFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
local instance newFintype : Fintype (fixedTorus phi (2*d)) := Fintype.ofFinite _
local instance orbitFintype : Fintype (Orbits (torusAutomorphism phi (2*d)).toEquiv) := Fintype.ofFinite _

def inclusion (x : fixedTorus phi d) : fixedTorus phi (2*d) :=
  SourceSquaredTorusPairingR6.squareEquiv phi d (MarkedSquaredScalarLabelsR6.inclusion L phi d x)

theorem inclusion_injective : Function.Injective (inclusion L phi d) :=
  (SourceSquaredTorusPairingR6.squareEquiv phi d).injective.comp
    (MarkedSquaredScalarLabelsR6.inclusion_injective L phi d)

theorem inclusion_square (x : fixedTorus phi d) :
    inclusion L phi d (torusAutomorphism phi d x)=
      torusAutomorphism phi (2*d) (inclusion L phi d x) := rfl

variable (lam : ScalarLabels L phi d n)

def pointPartition : fixedTorus phi (2*d) → YoungDiagram :=
  FinitePointPartitionInjectionR6.push (inclusion L phi d)
    (MarkedScalarLabelsR6.torusLabel L phi d n lam)

theorem pointPartition_value (x : fixedTorus phi (2*d)) :
    pointPartition L phi d n lam x=ScalarLabelPointExtensionR6.pointLabel L phi d n lam x.val := by
  have he := congrFun (FinitePointPartitionInjectionR6.push_comp (inclusion L phi d)
    (inclusion_injective L phi d) (MarkedScalarLabelsR6.torusLabel L phi d n lam)
    Subtype.val Subtype.val_injective) x.val
  rw [FinitePointPartitionInjectionR6.push_apply Subtype.val Subtype.val_injective] at he
  exact he

theorem pointPartition_invariant (x : fixedTorus phi (2*d)) :
    pointPartition L phi d n lam (torusAutomorphism phi (2*d) x)=pointPartition L phi d n lam x :=
  FinitePointPartitionInjectionR6.push_invariant (inclusion L phi d) (inclusion_injective L phi d)
    (MarkedScalarLabelsR6.torusLabel L phi d n lam)
    (torusAutomorphism phi d).toEquiv (torusAutomorphism phi (2*d)).toEquiv
    (inclusion_square L phi d) (points_invariant _ lam) x

theorem pointPartition_rank :
    MarkedSquareOrbitVectorsR6.rank (torusAutomorphism phi (2*d)).toEquiv
      (pointPartition L phi d n lam) (pointPartition_invariant L phi d n lam)=n := by
  unfold MarkedSquareOrbitVectorsR6.rank
  rw [descend_weighted_sum]
  rw [pointPartition,FinitePointPartitionInjectionR6.push_sum _ (inclusion_injective L phi d)]
  exact points_sum (torusAutomorphism phi d).toEquiv lam

variable (Lambda mu : YoungDiagram) (hdom : RemovableDomino Lambda mu)

include hdom in
theorem outside_pointPartition (x : fixedTorus phi (2*d)) :
    SourceSquareOrbitLabelsR6.pointPartition L phi d
      (MarkedScalarLabelsR6.outsideRank L phi d n Lambda lam)
      (MarkedSquaredScalarLabelsR6.outsideLabels L phi d n Lambda lam) x =
        outside (pointPartition L phi d n lam) Lambda x := by
  unfold SourceSquareOrbitLabelsR6.pointPartition
  rw [← ScalarLabelPointExtensionR6.pointLabel_apply,
    MarkedSquaredScalarLabelsR6.outside_full_points_eq,
    MarkedScalarLabelsR6.outside_full_points L phi d n Lambda mu lam hdom]
  simp only [outside,pointPartition_value]
  rfl

include hdom in
theorem outside_orbitPartition :
    SourceSquareOrbitLabelsR6.orbitPartition L phi d
      (MarkedScalarLabelsR6.outsideRank L phi d n Lambda lam)
      (MarkedSquaredScalarLabelsR6.outsideLabels L phi d n Lambda lam) =
        MarkedPureSquareOrbitR6.outsideOrbit (torusAutomorphism phi (2*d)).toEquiv
          (pointPartition L phi d n lam) (pointPartition_invariant L phi d n lam) Lambda := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => exact outside_pointPartition L phi d n lam Lambda mu hdom x

include hdom in
theorem middle_zero (hzero : MarkedScalarLabelsR6.middleRank L phi d n Lambda mu lam=0) :
    MarkedPointPartitionLabelsR6.middleRank (pointPartition L phi d n lam) Lambda mu=0 := by
  unfold MarkedPointPartitionLabelsR6.middleRank
  apply Finset.sum_eq_zero
  intro x _
  have hbot : middle (pointPartition L phi d n lam) Lambda mu x=⊥ := by
    change (if pointPartition L phi d n lam x=Lambda then mu else pointPartition L phi d n lam x)=⊥
    rw [pointPartition_value]
    by_cases hx : x.val∈fixedTorus phi d
    · let y : fixedTorus phi d := ⟨x.val,hx⟩
      change (if ScalarLabelPointExtensionR6.pointLabel L phi d n lam y.val=Lambda then mu
        else ScalarLabelPointExtensionR6.pointLabel L phi d n lam y.val)=⊥
      rw [ScalarLabelPointExtensionR6.pointLabel_apply]
      exact MarkedPureSquareOrbitR6.middle_eq_bot (MarkedScalarLabelsR6.torusLabel L phi d n lam)
        Lambda mu hzero y
    · rw [ScalarLabelPointExtensionR6.pointLabel_outside L phi d n lam x.val hx,
        if_neg (Ne.symm (MarkedScalarLabelsR6.chosen_ne_bot Lambda mu hdom))]
  rw [hbot]
  rfl

variable (R : Type*) [CommRing R] [Algebra ℚ R] (N : ℕ)

include hdom in
theorem fold_value (hzero : MarkedScalarLabelsR6.middleRank L phi d n Lambda mu lam=0) :
    (SourceSquareOrbitLabelsR6.vector L phi d (MarkedScalarLabelsR6.outsideRank L phi d n Lambda lam)
      (MarkedSquaredScalarLabelsR6.outsideLabels L phi d n Lambda lam) R N).val =
        MarkedSquareOrbitTensorR6.foldedProduct (torusAutomorphism phi (2*d)).toEquiv
          (pointPartition L phi d n lam) (pointPartition_invariant L phi d n lam) Lambda mu R N := by
  rw [SourceSquareOrbitLabelsR6.vector_val,outside_orbitPartition L phi d n lam Lambda mu hdom]
  exact MarkedPureSquareOrbitR6.polynomial_eq _ _ _ Lambda mu
    (middle_zero L phi d n lam Lambda mu hdom hzero) R N

end Feit.MarkedDoubledTorusFoldR6
