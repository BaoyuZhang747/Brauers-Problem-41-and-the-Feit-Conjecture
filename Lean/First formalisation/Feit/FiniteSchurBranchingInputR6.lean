import Feit.YoungDiagramDominoLegR6
import Feit.FiniteJacobiTrudiR3
import Feit.PartitionShapeEquivalenceR3

/-! Two narrow universal polynomial propositions, with no asserted inhabitant.
Macdonald (1995), I.3 Example 11 (2), printed 48/PDF59, gives the finite-variable
Murnaghan--Nakayama identity; r=1 and r=2 are used here. The r=1 specialization
also follows from Pieri I.5 (5.16), printed73/PDF84. Border-strip height is
occupied row count minus one (I.1, printed5/PDF16), the literal leg below.
The existing finite Jacobi--Trudi determinants have the same convention.
Stable bounds retain every partition in the given degree, including an empty
input diagram. No marked labels, orbit folds, character, induction or desired
coefficient conclusion occur. Use requires separate semantic registration. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteSchurBranchingInputR6
open FiniteJacobiTrudiR3 PartitionJordanStringsR3 PartitionShapeEquivalenceR3
open YoungDiagramRemovableDominoR6 YoungDiagramDominoLegR6

def OneBoxPieriInput : Prop :=
  ∀ (n : ℕ) (μ : YoungDiagram), μ.card+1≤n →
    MvPolynomial.psum (Fin n) ℚ 1 * schur (Fin n) ℚ μ =
      ∑ν : PartitionOf (μ.card+1), if μ≤ν.val then schur (Fin n) ℚ ν.val else 0

def TwoHookMurnaghanNakayamaInput : Prop :=
  ∀ (n : ℕ) (μ : YoungDiagram), μ.card+2≤n →
    MvPolynomial.psum (Fin n) ℚ 2 * schur (Fin n) ℚ μ =
      ∑ν : PartitionOf (μ.card+2), if RemovableDomino ν.val μ then
        ((-1 : ℚ)^leg ν.val μ) • schur (Fin n) ℚ ν.val else 0

end Feit.FiniteSchurBranchingInputR6
