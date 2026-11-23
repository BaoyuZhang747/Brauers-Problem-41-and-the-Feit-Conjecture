import Feit.StaircaseAllocationR2
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset

/-! Full staircase allocation support with positive orbit-degree weights.
Every residual is an actual Young diagram contained in the staircase. The
weighted removal budget and large-factor dominance force exactly one removed
box in every orbit, at the upper-right corner. Zero and multiple removals are
allowed in the domain and excluded by the proof, not by a support hypothesis.
This is the combinatorial argument of uniform_staircases.tex 164--173;
identification with the actual character/eta functional is separate. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.WeightedStaircaseAllocationR6
open StaircaseYoungDiagramsR2

variable {O : Type*} [Fintype O] (d : O → ℕ)

def weightedTranspose (σ : O → YoungDiagram) (i : ℕ) : ℕ :=
  ∑ o, d o * (σ o).transpose.rowLen i

def weightedResidual (a : ℕ) (i : ℕ) : ℕ :=
  (∑ o, d o) * (residual a).transpose.rowLen i

def removalBudget (a : ℕ) (σ : O → YoungDiagram) : Prop :=
  (∑ o, d o * removed (staircase a) (σ o)) = ∑ o, d o

theorem weightedTranspose_total {a : ℕ} (σ : O → YoungDiagram)
    (hσ : ∀ o, σ o ≤ staircase a) :
    (∑ i ∈ Finset.range a, weightedTranspose d σ i) =
      ∑ o, d o * (σ o).card := by
  simp only [weightedTranspose]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [← Finset.mul_sum, ← columns_card_of_le_staircase (hσ o) le_rfl]

theorem weightedResidual_total (a : ℕ) :
    (∑ i ∈ Finset.range (a-1), weightedResidual d a i) =
      (∑ o, d o) * (residual a).card := by
  simp only [weightedResidual, ← Finset.mul_sum, ← residual_columns_card]

theorem weighted_card_add_removals {a : ℕ} (σ : O → YoungDiagram)
    (hσ : ∀ o, σ o ≤ staircase a) :
    (∑ o, d o * (σ o).card) + (∑ o, d o * removed (staircase a) (σ o)) =
      (∑ o, d o) * (staircase a).card := by
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun o _ => by rw [← Nat.mul_add, card_add_removed (hσ o)]

theorem equal_total_size {a : ℕ} (ha : 0<a) (σ : O → YoungDiagram)
    (hσ : ∀ o, σ o ≤ staircase a) (hbudget : removalBudget d a σ) :
    (∑ i ∈ Finset.range a, weightedTranspose d σ i) =
      ∑ i ∈ Finset.range (a-1), weightedResidual d a i := by
  rw [weightedTranspose_total d σ hσ, weightedResidual_total]
  have ht := weighted_card_add_removals d σ hσ
  change (∑ o, d o * removed (staircase a) (σ o)) = ∑ o, d o at hbudget
  rw [hbudget] at ht
  have hr := congrArg (fun n => (∑ o, d o) * n) (residual_card_add_one a ha)
  rw [Nat.mul_add, Nat.mul_one] at hr
  omega

theorem weighted_removal_allocation (hd : ∀ o, 0<d o) (e : O → ℕ)
    (he : ∀ o, 1≤e o) (hbudget : (∑ o, d o * e o) = ∑ o, d o) :
    ∀ o, e o = 1 := by
  have hs : (∑ o, d o * e o) = (∑ o, d o) + ∑ o, d o * (e o-1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro o _
    have hh : e o = 1 + (e o-1) := by have := he o; omega
    conv_lhs => rw [hh, Nat.mul_add, Nat.mul_one]
  have hz : (∑ o, d o * (e o-1)) = 0 := by omega
  intro o
  have hl := Finset.single_le_sum (f := fun q => d q * (e q-1))
    (fun q _ => Nat.zero_le _) (Finset.mem_univ o)
  rw [hz] at hl
  have hp : e o-1 = 0 := by
    by_contra hn
    have := Nat.mul_pos (hd o) (Nat.pos_of_ne_zero hn)
    omega
  have := he o
  omega

/-- Literal full-support exclusion, without assuming that any orbit loses a
box or that an allocation is already a choice of removable corners. -/
theorem allocation_of_containment (hd : ∀ o, 0<d o) {a : ℕ} (ha : 0<a)
    (σ : O → YoungDiagram) (hσ : ∀ o, σ o ≤ staircase a)
    (hbudget : removalBudget d a σ)
    (hdom : DominatesParts (weightedTranspose d σ) (weightedResidual d a)) :
    ∀ o, removed (staircase a) (σ o) = 1 ∧ σ o = residual a := by
  have hz := last_part_zero_of_equal_size_and_dominance
    (weightedTranspose d σ) (weightedResidual d a) a ha
    (equal_total_size d ha σ hσ hbudget) hdom
  have habs : ∀ o, (0,a-1) ∉ σ o := by
    intro o
    have hl := Finset.single_le_sum
      (f := fun q => d q * (σ q).transpose.rowLen (a-1))
      (fun q _ => Nat.zero_le _) (Finset.mem_univ o)
    change _ ≤ weightedTranspose d σ (a-1) at hl
    rw [hz] at hl
    have hp : (σ o).transpose.rowLen (a-1) = 0 := by
      by_contra hn
      have := Nat.mul_pos (hd o) (Nat.pos_of_ne_zero hn)
      omega
    rw [YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.rowLen_transpose, hp]
    omega
  have he := weighted_removal_allocation d hd
    (fun o => removed (staircase a) (σ o))
    (fun o => removal_pos_of_first_corner_absent ha (σ o) (habs o)) hbudget
  exact fun o => ⟨he o, eq_residual_of_one_removal ha (σ o) (hσ o) (habs o) (he o)⟩

theorem weightedTranspose_residual (a : ℕ) :
    weightedTranspose d (fun _ => residual a) = weightedResidual d a := by
  funext i
  simp only [weightedTranspose, weightedResidual, Finset.sum_mul]

theorem allocation_iff_residual (hd : ∀ o, 0<d o) {a : ℕ} (ha : 0<a)
    (σ : O → YoungDiagram) (hσ : ∀ o, σ o ≤ staircase a) :
    (removalBudget d a σ ∧
      DominatesParts (weightedTranspose d σ) (weightedResidual d a)) ↔
      σ = fun _ => residual a := by
  constructor
  · rintro ⟨hb, hm⟩
    exact funext fun o => (allocation_of_containment d hd ha σ hσ hb hm o).2
  · rintro rfl
    constructor
    · simp only [removalBudget, removed_residual a ha, Nat.mul_one]
    · rw [weightedTranspose_residual]
      exact fun _ => le_rfl

/-- The entire finite domain of contained Young diagrams, including the
unchanged staircase, the empty diagram, and every intermediate subdiagram. -/
def Contained (a : ℕ) := {σ : YoungDiagram // σ ≤ staircase a}

instance containedFintype (a : ℕ) : Fintype (Contained a) :=
  Fintype.ofInjective
    (fun σ => (⟨σ.val.cells, Finset.mem_powerset.mpr σ.property⟩ :
      ↥((staircase a).cells.powerset)))
    (by
      intro σ τ h
      apply Subtype.ext
      apply YoungDiagram.ext
      exact congrArg Subtype.val h)

def residualChoice (a : ℕ) : O → Contained a := fun _ => ⟨residual a, residual_le a⟩

def fullAllocations (a : ℕ) : Finset (O → Contained a) :=
  Finset.univ.filter fun σ => removalBudget d a (fun o => (σ o).val) ∧
    DominatesParts (weightedTranspose d (fun o => (σ o).val)) (weightedResidual d a)

theorem fullAllocations_eq_singleton (hd : ∀ o, 0<d o) {a : ℕ} (ha : 0<a) :
    fullAllocations d a = {residualChoice (O := O) a} := by
  ext σ
  simp only [fullAllocations, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  rw [allocation_iff_residual d hd ha (fun o => (σ o).val) (fun o => (σ o).property)]
  constructor
  · intro h
    funext o
    exact Subtype.ext (congrFun h o)
  · rintro rfl
    rfl

theorem fullAllocations_card (hd : ∀ o, 0<d o) {a : ℕ} (ha : 0<a) :
    (fullAllocations d a).card = 1 := by
  rw [fullAllocations_eq_singleton d hd ha, Finset.card_singleton]

/-- Every finite allocation sum, with arbitrary coefficient values, reduces
to the actual residual allocation. The functional that supplies these values
is deliberately not postulated here. -/
theorem full_allocation_sum {A : Type*} [AddCommMonoid A]
    (hd : ∀ o, 0<d o) {a : ℕ} (ha : 0<a) (F : (O → Contained a) → A) :
    (∑ σ ∈ fullAllocations d a, F σ) = F (residualChoice a) := by
  rw [fullAllocations_eq_singleton d hd ha, Finset.sum_singleton]

theorem full_allocation_product_sum {A : Type*} [CommSemiring A]
    (hd : ∀ o, 0<d o) {a : ℕ} (ha : 0<a) (F : O → YoungDiagram → A) :
    (∑ σ ∈ fullAllocations d a, ∏ o, F o (σ o).val) =
      ∏ o, F o (residual a) := by
  exact full_allocation_sum d hd ha (fun σ => ∏ o, F o (σ o).val)

end Feit.WeightedStaircaseAllocationR6
