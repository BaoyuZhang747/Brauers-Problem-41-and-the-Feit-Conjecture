import Feit.StaircaseAllocationCoordinatesR6

/-! The Newton expansion and the character-label residual use transposed
diagrams. Consequently the surviving Newton corner is the last row, while
the manuscript residual deletes the first row's outer corner. This module
transports the actual coordinate exclusion through that literal transpose;
it never identifies these two residual conventions. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.StaircaseNewtonAllocationCoordinatesR6
open FiniteHomogeneousSymmetricR3 FiniteJacobiTrudiR3
open StaircaseYoungDiagramsR2 StaircaseSubsetDiagramsR6 StaircaseAdamsProductR6
open WeightedStaircaseAllocationR6 StaircaseAllocationCoordinatesR6
open HallLittlewoodFractionR3 HallLittlewoodIntegralBasisInputR3
open HallLittlewoodSchurTriangularityR3 SchurMonomialTriangularityInputR6

variable {O : Type*} [Fintype O] [DecidableEq O] {n a : ℕ}

theorem transpose_le_staircase {σ : YoungDiagram} (hσ : σ≤staircase a) :
    σ.transpose≤staircase a := by
  simpa only [staircase_transpose] using YoungDiagram.transpose_mono hσ

theorem removed_transpose {σ : YoungDiagram} (hσ : σ≤staircase a) :
    removed (staircase a) σ.transpose=removed (staircase a) σ := by
  have h₁ := card_add_removed hσ
  have h₂ := card_add_removed (transpose_le_staircase hσ)
  rw [PartitionShapeEquivalenceR3.card_transpose] at h₂
  omega

theorem stripDiagram_bottom (ha : 0<a) :
    stripDiagram a {(⟨a-1,by omega⟩ : Fin a)}=(residual a).transpose := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [mem_stripDiagram,YoungDiagram.mem_transpose]
  simp only [Prod.swap_prod_mk,mem_residual,Finset.mem_singleton,forall_eq,
    ne_eq,Prod.mk.injEq]
  omega

theorem transpose_strip_eq_residual_iff (ha : 0<a) (s : Finset (Fin a)) :
    (stripDiagram a s).transpose=residual a ↔ s={(⟨a-1,by omega⟩ : Fin a)} := by
  constructor
  · intro hs
    apply stripDiagram_injective a
    rw [stripDiagram_bottom ha,← hs,YoungDiagram.transpose_transpose]
  · rintro rfl
    rw [stripDiagram_bottom ha,YoungDiagram.transpose_transpose]

variable (w : O → ℕ) (s : O → Finset (Fin a))

theorem transposed_strip_budget (hbgt : allocationDegree w s=∑o,w o) :
    removalBudget w a (fun o => (stripDiagram a (s o)).transpose) := by
  simpa only [removalBudget,removed_transpose (stripDiagram_le a _),
    removed_stripDiagram,allocationDegree] using hbgt

variable (hn : a≤n) (ha : 0<a) (hbgt : allocationDegree w s=∑o,w o)
  (R : Type*) [CommRing R]

theorem newton_product_val :
    (FiniteSchurAdamsCoordinatesR6.productVector R w
      (fun o => (stripDiagram a (s o)).transpose.transpose.card)
      (fun o => transposeShape (stripDiagram a (s o)).transpose
        (transpose_le_staircase (stripDiagram_le a (s o))) hn)).val =
      ∏o,MvPolynomial.expand (w o)
        (jacobiTrudi (Fin n) R (fun i : Fin n => (stripDiagram a (s o)).rowLen i.val)) := by
  rw [FiniteSchurAdamsCoordinatesR6.productVector_val]
  apply Finset.prod_congr rfl
  intro o _
  apply congrArg (MvPolynomial.expand (w o))
  apply congrArg (jacobiTrudi (Fin n) R)
  funext i
  simp only [transposeShape_rows,YoungDiagram.transpose_transpose]

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (ht : SchurTriangularityInput h) (hm : SchurMonomialTriangularityInput)
  (f : Coeff →+* R)

def newtonCoefficient : R :=
  (SpecializedHallLittlewoodBasisR3.basis h hb f n
    (∑o,w o*(stripDiagram a (s o)).transpose.transpose.card)).repr
    (FiniteSchurAdamsCoordinatesR6.productVector R w
      (fun o => (stripDiagram a (s o)).transpose.transpose.card)
      (fun o => transposeShape (stripDiagram a (s o)).transpose
        (transpose_le_staircase (stripDiagram_le a (s o))) hn))
    (targetShape w (fun o => (stripDiagram a (s o)).transpose)
      (fun o => transpose_le_staircase (stripDiagram_le a (s o))) hn ha
      (transposed_strip_budget w s hbgt))

include ht hm

theorem newtonCoefficient_eq_zero (hw : ∀o,0<w o)
    (hne : s≠fun _ => {(⟨a-1,by omega⟩ : Fin a)}) :
    newtonCoefficient w s hn ha hbgt R h hb f=0 := by
  apply coefficient_eq_zero_of_ne_residual w _ _ hn ha _ R h hb ht hm f hw
  intro he
  apply hne
  funext o
  exact (transpose_strip_eq_residual_iff ha (s o)).mp (congrFun he o)

end Feit.StaircaseNewtonAllocationCoordinatesR6
