import Feit.MarkedSquaredScalarLabelsR6
import Feit.MarkedScalarLabelActionsR6

/-! Source-facing marked decomposition and reconstruction, with every
occurrence marked and the correct squared-Frobenius outside carrier in
unitary type. A removable domino is constructed from an actually occurring
nonstaircase diagram. No HC or rational parabolic data is supplied.
-/

noncomputable section
open scoped Classical
namespace Feit.MarkedScalarReconstructionR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open YoungDiagramRemovableDominoR6 StaircaseYoungDiagramsR2

def chosenMiddle (Λ : YoungDiagram) (hnon : ∀a,Λ≠staircase a) : YoungDiagram :=
  Classical.choose (exists_removable_domino_of_not_staircase Λ hnon)

theorem chosenMiddle_domino (Λ : YoungDiagram) (hnon : ∀a,Λ≠staircase a) :
    RemovableDomino Λ (chosenMiddle Λ hnon) :=
  Classical.choose_spec (exists_removable_domino_of_not_staircase Λ hnon)

variable (L : Type*) [Field L] (φ : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus φ d)]

theorem exists_marked_decomposition (lam : ScalarLabels L φ d n)
    (hnon : ∃o,∀a,lam.val o≠staircase a) :
    ∃Λ μ, RemovableDomino Λ μ ∧ (∃o,lam.val o=Λ) ∧
      0<MarkedScalarLabelsR6.outsideRank L φ d n Λ lam ∧
      n=2*MarkedScalarLabelsR6.outsideRank L φ d n Λ lam+
        MarkedScalarLabelsR6.middleRank L φ d n Λ μ lam ∧
      ∀x:Lˣ,ScalarLabelPointExtensionR6.pointLabel L φ d n lam x=
        if ScalarLabelPointExtensionR6.pointLabel L φ d _
          (MarkedScalarLabelsR6.outsideLabels L φ d n Λ lam) x≠⊥ then Λ
        else ScalarLabelPointExtensionR6.pointLabel L φ d _
          (MarkedScalarLabelsR6.middleLabels L φ d n Λ μ lam) x := by
  obtain ⟨o,ho⟩ := hnon
  let Λ := lam.val o
  let μ := chosenMiddle Λ ho
  have hd : RemovableDomino Λ μ := chosenMiddle_domino Λ ho
  have hocc : ∃o,lam.val o=Λ := ⟨o,rfl⟩
  refine ⟨Λ,μ,hd,hocc,MarkedScalarLabelsR6.outsideRank_pos L φ d n Λ lam hocc,
    MarkedScalarLabelsR6.rank_balance L φ d n Λ μ lam hd,?_⟩
  intro x
  rw [MarkedScalarLabelsR6.outside_full_points L φ d n Λ μ lam hd,
    MarkedScalarLabelsR6.middle_full_points L φ d n Λ μ lam hd]
  exact MarkedPointPartitionLabelsR6.reconstruct _ Λ μ x

variable [Finite (fixedTorus (φ^2) d)]

theorem squared_reconstruction_iff (Λ μ : YoungDiagram) (hdom : RemovableDomino Λ μ)
    (lam nu : ScalarLabels L φ d n) :
    lam=nu ↔
      ScalarLabelPointExtensionR6.pointLabel L (φ^2) d _
        (MarkedSquaredScalarLabelsR6.outsideLabels L φ d n Λ lam)=
      ScalarLabelPointExtensionR6.pointLabel L (φ^2) d _
        (MarkedSquaredScalarLabelsR6.outsideLabels L φ d n Λ nu) ∧
      ScalarLabelPointExtensionR6.pointLabel L φ d _
        (MarkedScalarLabelsR6.middleLabels L φ d n Λ μ lam)=
      ScalarLabelPointExtensionR6.pointLabel L φ d _
        (MarkedScalarLabelsR6.middleLabels L φ d n Λ μ nu) := by
  rw [MarkedSquaredScalarLabelsR6.outside_full_points_eq,
    MarkedSquaredScalarLabelsR6.outside_full_points_eq]
  exact MarkedScalarLabelsR6.reconstruction_iff L φ d n Λ μ lam hdom nu

end Feit.MarkedScalarReconstructionR6
