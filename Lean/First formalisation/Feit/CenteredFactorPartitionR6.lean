import Feit.PositiveStringPartitionR3
import Feit.CenteredScalarFiberCoordinatesR5

/-! A positive finite centered-string family, including each actual scalar
fiber, is explicitly reordered into the literal rows of its Young diagram.
The row equivalence and all length equalities are constructed, not assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.CenteredFactorPartitionR6

variable {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

def enumeratedLengths (i : Fin (Fintype.card S)) : ℕ :=
  lengths ((Fintype.equivFin S).symm i)

def shape : YoungDiagram := PositiveStringPartitionR3.diagram (enumeratedLengths lengths)

variable (hp : ∀ s, 0 < lengths s)

def rowEquiv : PartitionJordanStringsR3.Row (shape lengths) ≃ S :=
  (PositiveStringPartitionR3.rowEquiv (enumeratedLengths lengths)
    (fun i => hp ((Fintype.equivFin S).symm i))).trans (Fintype.equivFin S).symm

omit [DecidableEq S] in
theorem row_length (i : PartitionJordanStringsR3.Row (shape lengths)) :
    PartitionJordanStringsR3.lengths (shape lengths) i = lengths (rowEquiv lengths hp i) :=
  PositiveStringPartitionR3.row_length (enumeratedLengths lengths)
    (fun i => hp ((Fintype.equivFin S).symm i)) i

include hp in
theorem shape_card : (shape lengths).card = ∑ s, lengths s := by
  rw [← PartitionJordanStringsR3.sum_lengths]
  exact Fintype.sum_equiv (rowEquiv lengths hp) _ _ (row_length lengths hp)

def partition : PartitionJordanStringsR3.PartitionOf (∑ s, lengths s) :=
  ⟨shape lengths, shape_card lengths hp⟩

open CenteredLinearScalarCentralizerR5 CenteredScalarFiberCoordinatesR5
open WeightedZeroGradeBlocksR3
variable (s₀ : S)

include hp in
theorem fiber_positive (a : Weight (color lengths s₀))
    (s : Strings lengths s₀ a) : 0 < fiberLengths lengths s₀ a s := hp s.val

/-- The partition of each actual scalar fiber, with its actual dimension. -/
def fiberPartition (a : Weight (color lengths s₀)) :
    PartitionJordanStringsR3.PartitionOf (∑ s, fiberLengths lengths s₀ a s) :=
  partition (fiberLengths lengths s₀ a) (fiber_positive lengths hp s₀ a)

def fiberRowEquiv (a : Weight (color lengths s₀)) :
    PartitionJordanStringsR3.Row (fiberPartition lengths hp s₀ a).val ≃ Strings lengths s₀ a :=
  rowEquiv (fiberLengths lengths s₀ a) (fiber_positive lengths hp s₀ a)

theorem fiber_row_length (a : Weight (color lengths s₀))
    (i : PartitionJordanStringsR3.Row (fiberPartition lengths hp s₀ a).val) :
    PartitionJordanStringsR3.lengths (fiberPartition lengths hp s₀ a).val i =
      fiberLengths lengths s₀ a (fiberRowEquiv lengths hp s₀ a i) :=
  row_length (fiberLengths lengths s₀ a) (fiber_positive lengths hp s₀ a) i

end Feit.CenteredFactorPartitionR6
