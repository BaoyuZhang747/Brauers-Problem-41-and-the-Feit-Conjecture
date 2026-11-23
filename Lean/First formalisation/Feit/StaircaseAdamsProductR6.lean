import Feit.StaircaseNegativeLetterR6
import Feit.WeightedStaircaseAllocationR6

/-! Literal full product expansion and coefficient allocation for positive
orbit degrees. Each term uses an actual corner-subset Young diagram, and its
degree is the weighted number of removed cells. The large-covector filter is
then derived to have one term from the proved full allocation theorem. This
does not identify a character or eta functional with that filter. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.StaircaseAdamsProductR6
open Polynomial FiniteNewtonDeterminantR3 FiniteSchurAdamsOneBoxR6
open StaircaseYoungDiagramsR2 StaircaseSubsetDiagramsR6 StaircaseNegativeLetterR6
open WeightedStaircaseAllocationR6

variable {O : Type*} [Fintype O]
variable {A : Type*} [CommRing A] [Algebra ℚ A]

def allocationDegree (d : O → ℕ) {a : ℕ} (s : O → Finset (Fin a)) : ℕ :=
  ∑ o, d o * (s o).card

def allocationWeight (d : O → ℕ) (P : O → ℕ → A) (w : O → A)
    {a : ℕ} (s : O → Finset (Fin a)) : A :=
  ∏ o, diagramExpression (P o) (stripDiagram a (s o)) *
    (((-1:A)^(d o-1)*w o)^(s o).card)

theorem full_product (d : O → ℕ) (hd : ∀ o, 0<d o)
    (P : O → ℕ → A) (w : O → A) (a : ℕ) :
    (∏ o, diagramExpression (signedAdamsLetter (P o) (d o) (w o)) (staircase a)) =
      ∑ s : O → Finset (Fin a), C (allocationWeight d P w s) * X^(allocationDegree d s) := by
  simp_rw [staircase_signedAdams_full _ _ (hd _) _ a]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rfl

theorem full_product_coeff (d : O → ℕ) (hd : ∀ o, 0<d o)
    (P : O → ℕ → A) (w : O → A) (a e : ℕ) :
    (∏ o, diagramExpression (signedAdamsLetter (P o) (d o) (w o)) (staircase a)).coeff e =
      ∑ s ∈ (Finset.univ.filter fun s : O → Finset (Fin a) => allocationDegree d s=e),
        allocationWeight d P w s := by
  rw [full_product d hd P w a, finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  rw [coeff_C_mul_X_pow]
  by_cases he : allocationDegree d s=e
  · simp [he]
  · simp [he, Ne.symm he]

theorem corner_mem (a : ℕ) (s : Finset (Fin a)) (i : Fin a) :
    (i.val,a-1-i.val) ∈ cornerCells a s ↔ i∈s := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    have hji : j=i := Fin.ext (Prod.mk.inj he).1
    exact hji ▸ hj
  · intro h
    exact Finset.mem_image.mpr ⟨i,h,rfl⟩

theorem stripDiagram_injective (a : ℕ) : Function.Injective (stripDiagram a) := by
  intro s t h
  have hh : cornerCells a s = cornerCells a t := by
    rw [← stripDiagram_sdiff, ← stripDiagram_sdiff, h]
  ext i
  rw [← corner_mem a s i, hh, corner_mem]

theorem stripDiagram_top (a : ℕ) (ha : 0<a) :
    stripDiagram a {(⟨0,ha⟩ : Fin a)} = residual a := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [mem_stripDiagram, mem_residual]
  simp only [Finset.mem_singleton, forall_eq, ne_eq, Prod.mk.injEq, Nat.sub_zero]
  omega

def supportedAllocations (d : O → ℕ) (a : ℕ) : Finset (O → Finset (Fin a)) :=
  Finset.univ.filter fun s => allocationDegree d s=(∑ o, d o) ∧
    DominatesParts (weightedTranspose d (fun o => stripDiagram a (s o))) (weightedResidual d a)

theorem supportedAllocations_eq_singleton (d : O → ℕ) (hd : ∀ o, 0<d o)
    (a : ℕ) (ha : 0<a) :
    supportedAllocations d a = {fun _ => {(⟨0,ha⟩ : Fin a)}} := by
  ext s
  simp only [supportedAllocations, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hb, hm⟩
    have hb' : removalBudget d a (fun o => stripDiagram a (s o)) := by
      simpa only [removalBudget, removed_stripDiagram, allocationDegree] using hb
    have hall := allocation_of_containment d hd ha (fun o => stripDiagram a (s o))
      (fun o => stripDiagram_le a (s o)) hb' hm
    funext o
    apply stripDiagram_injective a
    rw [(hall o).2, stripDiagram_top]
  · rintro rfl
    constructor
    · simp only [allocationDegree, Finset.card_singleton, Nat.mul_one]
    · simp only [stripDiagram_top, weightedTranspose_residual]
      exact fun _ => le_rfl

theorem supported_allocation_weight_sum (d : O → ℕ) (hd : ∀ o, 0<d o)
    (P : O → ℕ → A) (w : O → A) (a : ℕ) (ha : 0<a) :
    (∑ s ∈ supportedAllocations d a, allocationWeight d P w s) =
      ∏ o, diagramExpression (P o) (residual a) * ((-1:A)^(d o-1)*w o) := by
  rw [supportedAllocations_eq_singleton d hd a ha, Finset.sum_singleton]
  simp only [allocationWeight, stripDiagram_top, Finset.card_singleton, pow_one]

end Feit.StaircaseAdamsProductR6
