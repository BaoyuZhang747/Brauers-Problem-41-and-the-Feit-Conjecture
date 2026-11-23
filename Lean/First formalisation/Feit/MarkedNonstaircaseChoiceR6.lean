import Feit.MarkedScalarReconstructionR6

/-! Named actual choices for the source nonstaircase marking. The selected
upper diagram occurs in the original scalar label, and the lower diagram
is the already constructed removable rim domino. These names allow the
actual lower groups and Brauer covers to be stated after the marking has
been derived, without supplying a domino or an occurrence as a premise. -/

noncomputable section
open scoped Classical
namespace Feit.MarkedNonstaircaseChoiceR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open StaircaseYoungDiagramsR2 YoungDiagramRemovableDominoR6

variable (L : Type*) [Field L] (phi : MulAut Lˣ) (d n : ℕ)
  [Finite (fixedTorus phi d)] (lam : ScalarLabels L phi d n)
  (hnon : ∃o,∀a,lam.val o≠staircase a)

def upper : YoungDiagram := lam.val (Classical.choose hnon)

theorem upper_nonstaircase : ∀a, upper L phi d n lam hnon ≠ staircase a :=
  Classical.choose_spec hnon

def lower : YoungDiagram :=
  MarkedScalarReconstructionR6.chosenMiddle (upper L phi d n lam hnon)
    (upper_nonstaircase L phi d n lam hnon)

theorem domino : RemovableDomino (upper L phi d n lam hnon) (lower L phi d n lam hnon) :=
  MarkedScalarReconstructionR6.chosenMiddle_domino _ (upper_nonstaircase L phi d n lam hnon)

theorem occurs : ∃o,lam.val o=upper L phi d n lam hnon :=
  ⟨Classical.choose hnon,rfl⟩

theorem outside_pos : 0 < MarkedScalarLabelsR6.outsideRank L phi d n
    (upper L phi d n lam hnon) lam :=
  MarkedScalarLabelsR6.outsideRank_pos L phi d n _ lam (occurs L phi d n lam hnon)

theorem rank_balance : n =
    2*MarkedScalarLabelsR6.outsideRank L phi d n (upper L phi d n lam hnon) lam +
      MarkedScalarLabelsR6.middleRank L phi d n (upper L phi d n lam hnon)
        (lower L phi d n lam hnon) lam :=
  MarkedScalarLabelsR6.rank_balance L phi d n _ _ lam (domino L phi d n lam hnon)

end Feit.MarkedNonstaircaseChoiceR6
