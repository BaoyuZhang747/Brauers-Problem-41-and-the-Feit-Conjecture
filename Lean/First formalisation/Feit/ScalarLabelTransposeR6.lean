import Feit.ScalarLabelWeightedSupportR6
import Feit.PartitionShapeEquivalenceR3

/-! Componentwise transpose on actual scalar-orbit labels. It preserves
the literal weighted rank, all point multiplicities, supported scalar
points and their full weighted stabilizer. It also preserves the actual
occurring nonstaircase condition. This is an algebraic convention change;
no relation between a geometric parameter and a character is asserted. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.ScalarLabelTransposeR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open BoundedPermutationOrbitsR3 FinitePointPartitionLabelsR6
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open PartitionShapeEquivalenceR3 StaircaseYoungDiagramsR2

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)]
local notation "f" => MulEquiv.toEquiv (torusAutomorphism phi d)
local instance boundedFinite : Finite (BoundedOrbits f n) :=
  Finite.of_injective Subtype.val Subtype.val_injective
local instance boundedFintype : Fintype (BoundedOrbits f n) := Fintype.ofFinite _

def transpose (lam : ScalarLabels L phi d n) : ScalarLabels L phi d n :=
  ⟨fun o => (lam.val o).transpose, by simpa only [card_transpose] using lam.property⟩

@[simp] theorem transpose_apply (lam : ScalarLabels L phi d n) (o : BoundedOrbits f n) :
    (transpose L phi d n lam).val o=(lam.val o).transpose := rfl

@[simp] theorem transpose_transpose (lam : ScalarLabels L phi d n) :
    transpose L phi d n (transpose L phi d n lam)=lam := by
  apply Subtype.ext
  funext o
  exact YoungDiagram.transpose_transpose _

def transposeEquiv : ScalarLabels L phi d n ≃ ScalarLabels L phi d n where
  toFun := transpose L phi d n
  invFun := transpose L phi d n
  left_inv := transpose_transpose L phi d n
  right_inv := transpose_transpose L phi d n

theorem weighted_rank (lam : ScalarLabels L phi d n) :
    ∑o,degree f o*((transpose L phi d n lam).val o).card=n :=
  (transpose L phi d n lam).property

theorem extend_transpose (lam : ScalarLabels L phi d n) (o : Orbits f) :
    extend f (transpose L phi d n lam) o=(extend f lam o).transpose := by
  unfold extend
  split_ifs
  · rfl
  · rfl

theorem points_transpose (lam : ScalarLabels L phi d n) (x : fixedTorus phi d) :
    points f (transpose L phi d n lam) x=(points f lam x).transpose :=
  extend_transpose L phi d n lam _

theorem pointLabel_transpose (lam : ScalarLabels L phi d n) (x : Lˣ) :
    pointLabel L phi d n (transpose L phi d n lam) x=
      (pointLabel L phi d n lam x).transpose := by
  by_cases hx : x∈fixedTorus phi d
  · rw [show x=(⟨x,hx⟩ : fixedTorus phi d).val from rfl,
      pointLabel_apply,pointLabel_apply]
    exact points_transpose L phi d n lam _
  · rw [pointLabel_outside L phi d n _ x hx,pointLabel_outside L phi d n _ x hx]
    rfl

theorem weight_transpose (lam : ScalarLabels L phi d n) :
    weight L phi d n (transpose L phi d n lam)=weight L phi d n lam := by
  funext x
  exact (congrArg YoungDiagram.card (pointLabel_transpose L phi d n lam x)).trans
    (card_transpose _)

theorem support_transpose (lam : ScalarLabels L phi d n) :
    WeightedScalarStabilizerR6.support (weight L phi d n (transpose L phi d n lam))=
      WeightedScalarStabilizerR6.support (weight L phi d n lam) := by
  rw [weight_transpose]

theorem weighted_stabilizer_transpose (lam : ScalarLabels L phi d n) :
    WeightedScalarStabilizerR6.stabilizer (weight L phi d n (transpose L phi d n lam))=
      WeightedScalarStabilizerR6.stabilizer (weight L phi d n lam) := by
  rw [weight_transpose]

theorem point_stabilizer_iff (lam : ScalarLabels L phi d n) (c : Lˣ) :
    (∀x,pointLabel L phi d n (transpose L phi d n lam) (c*x)=
      pointLabel L phi d n (transpose L phi d n lam) x) ↔
    (∀x,pointLabel L phi d n lam (c*x)=pointLabel L phi d n lam x) := by
  simp only [pointLabel_transpose]
  constructor
  · intro hh x
    have he := congrArg YoungDiagram.transpose (hh x)
    simpa only [YoungDiagram.transpose_transpose] using he
  · intro hh x
    exact congrArg YoungDiagram.transpose (hh x)

theorem transpose_eq_staircase_iff (Lambda : YoungDiagram) (a : ℕ) :
    Lambda.transpose=staircase a ↔ Lambda=staircase a := by
  constructor
  · intro he
    have hh := congrArg YoungDiagram.transpose he
    simpa only [YoungDiagram.transpose_transpose,staircase_transpose] using hh
  · intro he
    rw [he,staircase_transpose]

theorem occurring_nonstaircase_iff (lam : ScalarLabels L phi d n) :
    (∃o,∀a,(transpose L phi d n lam).val o≠staircase a) ↔
      (∃o,∀a,lam.val o≠staircase a) := by
  simp only [transpose_apply,ne_eq,transpose_eq_staircase_iff]

end Feit.ScalarLabelTransposeR6
