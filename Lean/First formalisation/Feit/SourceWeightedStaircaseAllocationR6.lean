import Feit.WeightedStaircaseAllocationR6

/-! Literal uniform source allocation at uniform_staircases.tex 164--173.
The second covector is (ka,k(a-1),...,2k), padded by zero. Positive orbit
degrees sum to k; allocation of k boxes is expressed by the weighted number
of actual removed cells. The residual cell set and permutation invariance
are conclusions. The top multiplicities, branching-line trace, and equality
with the actual character/eta functional are not claimed here. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceWeightedStaircaseAllocationR6
open StaircaseYoungDiagramsR2 WeightedStaircaseAllocationR6

def largeCovectorParts (a k i : ℕ) : ℕ :=
  if i < a-1 then k*(a-i) else 0

theorem largeCovectorParts_one_based {a k i : ℕ} (hi : 1≤i) (hia : i<a) :
    largeCovectorParts a k (i-1) = k*(a+1-i) := by
  rw [largeCovectorParts, if_pos (show i-1<a-1 by omega)]
  congr 1
  omega

theorem largeCovectorParts_zero_after {a k i : ℕ} (hi : a-1≤i) :
    largeCovectorParts a k i = 0 := by
  exact if_neg (by omega)

variable {O : Type*} [Fintype O] (d : O → ℕ)

theorem weightedResidual_eq_largeCovector {a k : ℕ} (hk : (∑ o, d o)=k) :
    weightedResidual d a = largeCovectorParts a k := by
  funext i
  simp only [weightedResidual, hk, residual_transpose_rowLen, largeCovectorParts]
  by_cases hi : i<a-1
  · rw [if_pos hi, if_pos (show i+1<a by omega)]
  · rw [if_neg hi, if_neg (show ¬ i+1<a by omega), Nat.mul_zero]

/-- No one-box support assumption: all zero and multiple removals are
excluded by the budget and dominance of the literal large covector. -/
theorem uniform_allocation (hd : ∀ o, 0<d o) {a k : ℕ} (ha : 2≤a)
    (hk : (∑ o, d o)=k) (σ : O → YoungDiagram)
    (hσ : ∀ o, σ o ≤ staircase a)
    (hbudget : (∑ o, d o * removed (staircase a) (σ o))=k)
    (hdom : DominatesParts (weightedTranspose d σ) (largeCovectorParts a k)) :
    (∀ o, removed (staircase a) (σ o)=1 ∧
      (staircase a).cells \ (σ o).cells = {(0,a-1)} ∧ σ o=residual a) ∧
    (∀ e : O ≃ O, σ ∘ e = σ) := by
  have ha' : 0<a := by omega
  have hb : removalBudget d a σ := hbudget.trans hk.symm
  rw [← weightedResidual_eq_largeCovector d hk] at hdom
  have hall := allocation_of_containment d hd ha' σ hσ hb hdom
  constructor
  · intro o
    refine ⟨(hall o).1, ?_, (hall o).2⟩
    rw [(hall o).2]
    exact residual_sdiff a ha'
  · intro e
    funext o
    exact (hall (e o)).2.trans (hall o).2.symm

def sourceAllocations (a k : ℕ) : Finset (O → Contained a) :=
  Finset.univ.filter fun σ =>
    (∑ o, d o * removed (staircase a) (σ o).val)=k ∧
      DominatesParts (weightedTranspose d (fun o => (σ o).val)) (largeCovectorParts a k)

theorem sourceAllocations_eq_full {a k : ℕ} (hk : (∑ o, d o)=k) :
    sourceAllocations d a k = fullAllocations d a := by
  simp only [sourceAllocations, fullAllocations, removalBudget, hk,
    weightedResidual_eq_largeCovector d hk]

theorem source_allocation_sum {A : Type*} [AddCommMonoid A]
    (hd : ∀ o, 0<d o) {a k : ℕ} (ha : 2≤a) (hk : (∑ o, d o)=k)
    (F : (O → Contained a) → A) :
    (∑ σ ∈ sourceAllocations d a k, F σ) = F (residualChoice a) := by
  rw [sourceAllocations_eq_full d hk]
  exact full_allocation_sum d hd (by omega) F

end Feit.SourceWeightedStaircaseAllocationR6
