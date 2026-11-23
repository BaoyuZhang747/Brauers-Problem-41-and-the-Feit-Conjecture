import Feit.FiniteSchurAdamsCoordinatesR6
import Feit.StaircaseAdamsProductR6
import Feit.PartitionShapeEquivalenceR3

/-! Actual specialized Hall--Littlewood coordinates for every contained
staircase residual. The removal budget supplies the target's actual degree.
Dominance of that coordinate forces the single upper-right removal in every
orbit, so all other residual allocations have coefficient zero. The target
and all local Schur polynomials are constructed from literal Young diagrams;
no exclusion, desired coefficient, or character-functional identity is input. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.StaircaseAllocationCoordinatesR6
open FiniteHomogeneousSymmetricR3 FiniteShapeDominanceR3
open PartitionShapeEquivalenceR3 FiniteSchurMonomialSupportR6
open StaircaseYoungDiagramsR2 WeightedStaircaseAllocationR6
open HallLittlewoodFractionR3 HallLittlewoodIntegralBasisInputR3
open HallLittlewoodSchurTriangularityR3 SchurMonomialTriangularityInputR6

variable {O : Type*} [Fintype O] [DecidableEq O] {n a : ℕ}

theorem transpose_height_le {σ : YoungDiagram} (hσ : σ≤staircase a) :
    σ.transpose.colLen 0≤a := by
  by_contra h
  have hc : (a,0)∈σ.transpose := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hs := hσ (YoungDiagram.mem_transpose.mp hc)
  simpa only [Prod.swap_prod_mk,mem_staircase,Nat.zero_add,Nat.lt_irrefl] using hs

def transposeShape (σ : YoungDiagram) (hσ : σ≤staircase a) (hn : a≤n) :
    Shapes n σ.transpose.card :=
  ofBounded ⟨⟨σ.transpose,rfl⟩,(transpose_height_le hσ).trans hn⟩

@[simp] theorem transposeShape_rows (σ : YoungDiagram) (hσ : σ≤staircase a)
    (hn : a≤n) (i : Fin n) :
    rows (transposeShape σ hσ hn) i=σ.transpose.rowLen i.val := rfl

theorem transposeShape_diagram (σ : YoungDiagram) (hσ : σ≤staircase a)
    (hn : a≤n) : diagram (transposeShape σ hσ hn)=σ.transpose :=
  congrArg (fun q => q.val.val)
    (toBounded_ofBounded ⟨⟨σ.transpose,rfl⟩,(transpose_height_le hσ).trans hn⟩)

theorem weighted_diagram_rowLen (w k : O → ℕ) (ν : ∀o,Shapes n (k o)) (i : ℕ) :
    (diagram (weightedShape w k ν)).rowLen i =
      ∑o,w o*(diagram (ν o)).rowLen i := by
  simp only [diagram_rowLen]
  by_cases hi : i<n
  · simp only [dif_pos hi,weightedShape_rows]
  · simp only [dif_neg hi,Nat.mul_zero,Finset.sum_const_zero]

theorem dominates_diagram_iff {d : ℕ} (ν μ : Shapes n d) :
    Dominates ν μ ↔ DominatesParts (diagram ν).rowLen (diagram μ).rowLen := by
  simp only [Dominates,DominatesParts,rowPrefix,diagram_rowLen,paddedRow]

variable (w : O → ℕ) (σ : O → YoungDiagram)
  (hσ : ∀o,σ o≤staircase a) (hn : a≤n) (ha : 0<a)
  (hbgt : removalBudget w a σ)

include hσ ha hbgt in
theorem weighted_degree_eq_residual :
    (∑o,w o*(σ o).transpose.card) =
      ∑o,w o*(residual a).transpose.card := by
  simp only [card_transpose,← Finset.sum_mul]
  have he := WeightedStaircaseAllocationR6.equal_total_size w ha σ hσ hbgt
  rw [weightedTranspose_total w σ hσ,weightedResidual_total] at he
  exact he

def targetShape : Shapes n (∑o,w o*(σ o).transpose.card) :=
  (weighted_degree_eq_residual w σ hσ ha hbgt).symm ▸
    weightedShape w (fun _ => (residual a).transpose.card)
      (fun _ => transposeShape (residual a) (residual_le a) hn)

theorem diagram_cast {b c : ℕ} (e : b=c) (μ : Shapes n b) :
    diagram (e ▸ μ)=diagram μ := by cases e; rfl

theorem targetShape_rowLen (i : ℕ) :
    (diagram (targetShape w σ hσ hn ha hbgt)).rowLen i=weightedResidual w a i := by
  unfold targetShape
  rw [diagram_cast,weighted_diagram_rowLen]
  simp only [transposeShape_diagram,weightedResidual,Finset.sum_mul]

theorem allocation_dominates_iff :
    Dominates (weightedShape w (fun o => (σ o).transpose.card)
      (fun o => transposeShape (σ o) (hσ o) hn))
      (targetShape w σ hσ hn ha hbgt) ↔
    DominatesParts (weightedTranspose w σ) (weightedResidual w a) := by
  rw [dominates_diagram_iff]
  have hl : (diagram (weightedShape w (fun o => (σ o).transpose.card)
      (fun o => transposeShape (σ o) (hσ o) hn))).rowLen=weightedTranspose w σ := by
    funext i
    rw [weighted_diagram_rowLen]
    simp only [transposeShape_diagram,weightedTranspose]
  have hr : (diagram (targetShape w σ hσ hn ha hbgt)).rowLen=weightedResidual w a :=
    funext (targetShape_rowLen w σ hσ hn ha hbgt)
  rw [hl,hr]

variable (R : Type*) [CommRing R]
  (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (ht : SchurTriangularityInput h) (hm : SchurMonomialTriangularityInput)
  (f : Coeff →+* R)

include ht hm

theorem coefficient_eq_zero_of_ne_residual (hw : ∀o,0<w o)
    (hne : σ≠fun _ => residual a) :
    (SpecializedHallLittlewoodBasisR3.basis h hb f n
      (∑o,w o*(σ o).transpose.card)).repr
      (FiniteSchurAdamsCoordinatesR6.productVector R w (fun o => (σ o).transpose.card)
        (fun o => transposeShape (σ o) (hσ o) hn))
      (targetShape w σ hσ hn ha hbgt)=0 := by
  apply FiniteSchurAdamsCoordinatesR6.coefficient_eq_zero R w _ _ h hb ht hm f
  intro hdom
  have hd := (allocation_dominates_iff w σ hσ hn ha hbgt).mp hdom
  exact hne (funext fun o =>
    (allocation_of_containment w hw ha σ hσ hbgt hd o).2)

end Feit.StaircaseAllocationCoordinatesR6
