import Feit.StaircaseNewtonAllocationCoordinatesR6

/-! The literal sum of actual Hall--Littlewood coordinates over all Newton
corner allocations with the required weighted degree has one surviving term.
The coefficient at that term is derived from the actual Schur Adams product's
leading coefficient. Scalar weights are arbitrary, so later signed-character
consumers can retain their exact factors. No character-functional equality is
asserted or supplied here. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.StaircaseAllocationCoordinateSumR6
open FiniteHomogeneousSymmetricR3 FiniteSchurMonomialSupportR6
open PartitionShapeEquivalenceR3 StaircaseYoungDiagramsR2
open WeightedStaircaseAllocationR6 StaircaseSubsetDiagramsR6 StaircaseAdamsProductR6
open StaircaseAllocationCoordinatesR6 StaircaseNewtonAllocationCoordinatesR6
open HallLittlewoodFractionR3 HallLittlewoodIntegralBasisInputR3
open HallLittlewoodSchurTriangularityR3 SchurMonomialTriangularityInputR6

variable {O : Type*} [Fintype O] [DecidableEq O] {n a : ℕ}
  (w : O → ℕ) (σ : O → YoungDiagram) (hσ : ∀o,σ o≤staircase a)
  (hn : a≤n) (ha : 0<a) (hbgt : removalBudget w a σ)

theorem targetShape_eq_weightedShape (he : σ=fun _ => residual a) :
    targetShape w σ hσ hn ha hbgt =
      weightedShape w (fun o => (σ o).transpose.card)
        (fun o => transposeShape (σ o) (hσ o) hn) := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hl := targetShape_rowLen w σ hσ hn ha hbgt i.val
  rw [diagram_rowLen_fin] at hl
  change rows (targetShape w σ hσ hn ha hbgt) i =
    rows (weightedShape w (fun o => (σ o).transpose.card)
      (fun o => transposeShape (σ o) (hσ o) hn)) i
  rw [weightedShape_rows]
  simpa only [he,transposeShape_rows,weightedResidual,Finset.sum_mul] using hl

variable (R : Type*) [CommRing R]
  (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (ht : SchurTriangularityInput h) (hm : SchurMonomialTriangularityInput)
  (f : Coeff →+* R)

include ht hm in
theorem coefficient_eq_one_of_residual (hw : ∀o,0<w o)
    (he : σ=fun _ => residual a) :
    (SpecializedHallLittlewoodBasisR3.basis h hb f n
      (∑o,w o*(σ o).transpose.card)).repr
      (FiniteSchurAdamsCoordinatesR6.productVector R w (fun o => (σ o).transpose.card)
        (fun o => transposeShape (σ o) (hσ o) hn))
      (targetShape w σ hσ hn ha hbgt)=1 := by
  rw [targetShape_eq_weightedShape w σ hσ hn ha hbgt he]
  exact FiniteSchurAdamsCoordinatesR6.coefficient_top R w _ _ h hb ht hm f
    (fun o => Nat.ne_of_gt (hw o))

def BudgetChoices (w : O → ℕ) (a : ℕ) :=
  {s : O → Finset (Fin a) // allocationDegree w s=∑o,w o}

instance budgetChoicesFintype (w : O → ℕ) (a : ℕ) : Fintype (BudgetChoices w a) :=
  inferInstanceAs (Fintype {s : O → Finset (Fin a) // allocationDegree w s=∑o,w o})

def lastBudgetChoice : BudgetChoices w a :=
  ⟨fun _ => {(⟨a-1,Nat.sub_lt ha (by decide)⟩ : Fin a)},by
    simp only [allocationDegree,Finset.card_singleton,Nat.mul_one]⟩

include ht hm in
theorem newtonCoefficient_last (hw : ∀o,0<w o) :
    newtonCoefficient w (lastBudgetChoice w ha).val hn ha
      (lastBudgetChoice w ha).property R h hb f=1 := by
  unfold newtonCoefficient
  apply coefficient_eq_one_of_residual w _ _ hn ha _ R h hb ht hm f hw
  funext o
  change (stripDiagram a {(⟨a-1,by omega⟩ : Fin a)}).transpose=residual a
  rw [stripDiagram_bottom ha,YoungDiagram.transpose_transpose]

include ht hm in
theorem weighted_coordinate_sum (hw : ∀o,0<w o) (c : BudgetChoices w a → R) :
    (∑s : BudgetChoices w a,c s *
      newtonCoefficient w s.val hn ha s.property R h hb f)=c (lastBudgetChoice w ha) := by
  rw [Finset.sum_eq_single (lastBudgetChoice w ha)]
  · rw [newtonCoefficient_last w hn ha R h hb ht hm f hw,mul_one]
  · intro s _ hne
    have hs : s.val≠fun _ => {(⟨a-1,by omega⟩ : Fin a)} := by
      intro he
      apply hne
      exact Subtype.ext he
    rw [newtonCoefficient_eq_zero w s.val hn ha s.property R h hb ht hm f hw hs,
      mul_zero]
  · simp

end Feit.StaircaseAllocationCoordinateSumR6
