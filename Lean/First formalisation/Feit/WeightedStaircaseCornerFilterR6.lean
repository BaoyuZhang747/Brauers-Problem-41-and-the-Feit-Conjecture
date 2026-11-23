import Feit.StaircaseOneBoxBranchingR6
import Feit.StaircaseAllocationR2

/-! The actual corner choices in the one-box branching expression, weighted
by their positive orbit degrees. Large-factor dominance selects exactly the
upper-right corner in every orbit. The finite filtered polynomial sum is
evaluated; no equality with a character or eta functional is asserted. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.WeightedStaircaseCornerFilterR6
open StaircaseYoungDiagramsR2 StaircaseOneBoxBranchingR6 FiniteNewtonDeterminantR3

variable {O : Type*} [Fintype O] (d : O → ℕ)

def weightedTranspose (a : ℕ) (t : O → Fin a) (i : ℕ) : ℕ :=
  ∑ o, d o * (cornerDeleted a (t o)).transpose.rowLen i

def weightedResidual (a : ℕ) (i : ℕ) : ℕ :=
  (∑ o, d o) * (residual a).transpose.rowLen i

theorem cornerDeleted_le (a : ℕ) (t : Fin a) : cornerDeleted a t ≤ staircase a := by
  rintro ⟨i,j⟩ h
  exact (mem_staircase a i j).mpr ((mem_cornerDeleted a t i j).mp h).1

theorem cornerDeleted_card (a : ℕ) (ha : 0<a) (t : Fin a) :
    (cornerDeleted a t).card = (residual a).card := by
  have hc := card_add_removed (cornerDeleted_le a t)
  rw [removed_cornerDeleted] at hc
  have hr := residual_card_add_one a ha
  omega

theorem weighted_total (a : ℕ) (ha : 0<a) (t : O → Fin a) :
    (∑ i ∈ Finset.range a, weightedTranspose d a t i) =
      ∑ i ∈ Finset.range (a-1), weightedResidual d a i := by
  simp only [weightedTranspose, weightedResidual]
  rw [Finset.sum_comm, ← Finset.mul_sum, ← residual_columns_card]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro o _
  rw [← columns_card_of_le_staircase (cornerDeleted_le a (t o)) le_rfl,
    cornerDeleted_card a ha]

theorem dominance_iff_top_corners (hd : ∀ o, 0<d o) (a : ℕ) (ha : 0<a)
    (t : O → Fin a) :
    DominatesParts (weightedTranspose d a t) (weightedResidual d a) ↔
      t = fun _ => (⟨0,ha⟩ : Fin a) := by
  constructor
  · intro hdom
    have hz := last_part_zero_of_equal_size_and_dominance
      (weightedTranspose d a t) (weightedResidual d a) a ha
      (weighted_total d a ha t) hdom
    funext o
    have hs := Finset.single_le_sum
      (f := fun q => d q * (cornerDeleted a (t q)).transpose.rowLen (a-1))
      (fun q _ => Nat.zero_le _) (Finset.mem_univ o)
    change _ ≤ weightedTranspose d a t (a-1) at hs
    rw [hz] at hs
    have hp : (cornerDeleted a (t o)).transpose.rowLen (a-1) = 0 := by
      by_contra hn
      have := Nat.mul_pos (hd o) (Nat.pos_of_ne_zero hn)
      omega
    have habs : (0,a-1) ∉ cornerDeleted a (t o) := by
      rw [YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.rowLen_transpose, hp]
      omega
    rw [mem_cornerDeleted] at habs
    have ht := (t o).isLt
    have he : (t o).val = 0 := by
      simp only [ne_eq, Prod.mk.injEq] at habs
      omega
    exact Fin.ext he
  · rintro rfl
    have he : weightedTranspose d a (fun _ => (⟨0,ha⟩ : Fin a)) = weightedResidual d a := by
      funext i
      simp only [weightedTranspose, weightedResidual, cornerDeleted_zero,
        Finset.sum_mul]
    rw [he]
    exact fun _ => le_rfl

def admissibleChoices (a : ℕ) : Finset (O → Fin a) :=
  Finset.univ.filter (fun t =>
    DominatesParts (weightedTranspose d a t) (weightedResidual d a))

theorem admissibleChoices_eq_singleton (hd : ∀ o, 0<d o) (a : ℕ) (ha : 0<a) :
    admissibleChoices d a = {fun _ => (⟨0,ha⟩ : Fin a)} := by
  ext t
  simp only [admissibleChoices, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, dominance_iff_top_corners d hd a ha]

theorem admissibleChoices_card (hd : ∀ o, 0<d o) (a : ℕ) (ha : 0<a) :
    (admissibleChoices d a).card = 1 := by
  rw [admissibleChoices_eq_singleton d hd a ha, Finset.card_singleton]

variable {A : Type*} [CommRing A] [Algebra ℚ A]

def filteredBranching (P : O → ℕ → A) (a : ℕ) : A :=
  ∑ t ∈ admissibleChoices d a, ∏ o, diagramExpression (P o) (cornerDeleted a (t o))

theorem filteredBranching_eq_residual (hd : ∀ o, 0<d o)
    (P : O → ℕ → A) (a : ℕ) (ha : 0<a) :
    filteredBranching d P a = ∏ o, diagramExpression (P o) (residual a) := by
  rw [filteredBranching, admissibleChoices_eq_singleton d hd a ha, Finset.sum_singleton]
  simp only [cornerDeleted_zero]

end Feit.WeightedStaircaseCornerFilterR6
