import Feit.SourceScalarDomainPointsR6
import Feit.MarkedSquaredScalarLabelsR6

/-! Actual marked lower labels under scalar domain automorphisms. Every
occurrence is retained, both lower ranks are derived invariant, and the
unitary outside label uses the true squared-Frobenius carrier. The middle
rank is allowed to be zero. No character or HC hypothesis occurs. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.MarkedScalarDomainR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open SourceScalarDomainLabelsR6 SourceScalarDomainPointsR6 FiniteTorusDomainActionR6
open ScalarLabelPointExtensionR6 MarkedScalarLabelsR6
open YoungDiagramRemovableDominoR6

variable (L : Type*) [Field L] (φ a : MulAut Lˣ) (hc : Commute φ a)
  (d n : ℕ) [Finite (fixedTorus φ d)] (Λ μ : YoungDiagram)
  (lam : ScalarLabels L φ d n)
local instance : Fintype (fixedTorus φ d) := Fintype.ofFinite _

theorem outsideRank_domain :
    outsideRank L φ d n Λ (scalarLabelDomain φ a hc d n lam) =
      outsideRank L φ d n Λ lam := by
  unfold outsideRank MarkedPointPartitionLabelsR6.outsideRank
  rw [← Equiv.sum_comp (torusEquiv φ a hc d).symm.toEquiv]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (fun y : YoungDiagram =>
    (if y = Λ then MarkedPointPartitionLabelsR6.oneBox else ⊥).card)
    (points_domain L φ a hc d n lam x)

theorem middleRank_domain :
    middleRank L φ d n Λ μ (scalarLabelDomain φ a hc d n lam) =
      middleRank L φ d n Λ μ lam := by
  unfold middleRank MarkedPointPartitionLabelsR6.middleRank
  rw [← Equiv.sum_comp (torusEquiv φ a hc d).symm.toEquiv]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (fun y : YoungDiagram => (if y = Λ then μ else y).card)
    (points_domain L φ a hc d n lam x)

theorem outside_full_domain (hdom : RemovableDomino Λ μ) (x : Lˣ) :
    pointLabel L φ d _ (outsideLabels L φ d n Λ (scalarLabelDomain φ a hc d n lam))
      (a.symm x) = pointLabel L φ d _ (outsideLabels L φ d n Λ lam) x := by
  rw [outside_full_points L φ d n Λ μ _ hdom, outside_full_points L φ d n Λ μ _ hdom]
  exact (marking_domain L φ a hc d n lam Λ μ x).1

theorem middle_full_domain (hdom : RemovableDomino Λ μ) (x : Lˣ) :
    pointLabel L φ d _ (middleLabels L φ d n Λ μ (scalarLabelDomain φ a hc d n lam))
      (a.symm x) = pointLabel L φ d _ (middleLabels L φ d n Λ μ lam) x := by
  rw [middle_full_points L φ d n Λ μ _ hdom, middle_full_points L φ d n Λ μ _ hdom]
  exact (marking_domain L φ a hc d n lam Λ μ x).2

omit a hc n Λ μ lam in
theorem pointLabel_cast {r s : ℕ} (hrs : r = s) (lab : ScalarLabels L φ d r) :
    pointLabel L φ d s (cast (congrArg (ScalarLabels L φ d) hrs) lab) =
      pointLabel L φ d r lab := by
  subst s
  rfl

theorem outside_labels_domain (hdom : RemovableDomino Λ μ) :
    cast (congrArg (ScalarLabels L φ d) (outsideRank_domain L φ a hc d n Λ lam))
      (outsideLabels L φ d n Λ (scalarLabelDomain φ a hc d n lam)) =
      scalarLabelDomain φ a hc d (outsideRank L φ d n Λ lam) (outsideLabels L φ d n Λ lam) := by
  apply pointLabel_injective L φ d _
  rw [pointLabel_cast L φ d (outsideRank_domain L φ a hc d n Λ lam)]
  funext x
  obtain ⟨x,rfl⟩ := a.symm.surjective x
  rw [pointLabel_domain]
  exact outside_full_domain L φ a hc d n Λ μ lam hdom x

theorem middle_labels_domain (hdom : RemovableDomino Λ μ) :
    cast (congrArg (ScalarLabels L φ d) (middleRank_domain L φ a hc d n Λ μ lam))
      (middleLabels L φ d n Λ μ (scalarLabelDomain φ a hc d n lam)) =
      scalarLabelDomain φ a hc d (middleRank L φ d n Λ μ lam) (middleLabels L φ d n Λ μ lam) := by
  apply pointLabel_injective L φ d _
  rw [pointLabel_cast L φ d (middleRank_domain L φ a hc d n Λ μ lam)]
  funext x
  obtain ⟨x,rfl⟩ := a.symm.surjective x
  rw [pointLabel_domain]
  exact middle_full_domain L φ a hc d n Λ μ lam hdom x

variable [Finite (fixedTorus (φ^2) d)]

theorem squared_outside_full_domain (hdom : RemovableDomino Λ μ) (x : Lˣ) :
    pointLabel L (φ^2) d _
      (MarkedSquaredScalarLabelsR6.outsideLabels L φ d n Λ (scalarLabelDomain φ a hc d n lam))
      (a.symm x) = pointLabel L (φ^2) d _ (MarkedSquaredScalarLabelsR6.outsideLabels L φ d n Λ lam) x := by
  rw [MarkedSquaredScalarLabelsR6.outside_full_points_eq,
    MarkedSquaredScalarLabelsR6.outside_full_points_eq]
  exact outside_full_domain L φ a hc d n Λ μ lam hdom x

theorem squared_outside_labels_domain (hdom : RemovableDomino Λ μ) :
    cast (congrArg (ScalarLabels L (φ^2) d) (outsideRank_domain L φ a hc d n Λ lam))
      (MarkedSquaredScalarLabelsR6.outsideLabels L φ d n Λ (scalarLabelDomain φ a hc d n lam)) =
      scalarLabelDomain (φ^2) a (hc.pow_left 2) d (outsideRank L φ d n Λ lam)
        (MarkedSquaredScalarLabelsR6.outsideLabels L φ d n Λ lam) := by
  apply pointLabel_injective L (φ^2) d _
  rw [pointLabel_cast L (φ^2) d (outsideRank_domain L φ a hc d n Λ lam)]
  funext x
  obtain ⟨x,rfl⟩ := a.symm.surjective x
  rw [pointLabel_domain]
  exact squared_outside_full_domain L φ a hc d n Λ μ lam hdom x

end Feit.MarkedScalarDomainR6
