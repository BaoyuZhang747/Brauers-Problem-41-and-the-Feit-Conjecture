import Feit.WeightedMixedStaircaseAllocationR6
import Feit.SourceUnequalDualSupportR6
import Feit.SourceUnequalAllocationShapesR6
import Feit.StaircaseAllocationCoordinatesR6

/-! Full weighted allocation on the original same-psi unequal dual support.
Both colour masses are derived from the actual nested cosets. The target is
the literal remaining shortest-string covector, and all contained residuals
are allowed before the budget and dominance exclude the other choices. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUnequalWeightedAllocationR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6
open StaircaseYoungDiagramsR2 FiniteDualSupportAdamsR6
open WeightedStaircaseAllocationR6 SourceUnequalDualSupportR6
open SourceUnequalAllocationShapesR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀x,φ x=x^Q) (hQ : (Q:L)=0)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p)
  (lam : Lˣ) (hstable : Stable φ k lam) (a b : ℕ) (ha : 0<a) (hb : 0<b)
  [Finite (fixedTorus φ (rank k a b).factorial)]

local notation "N" => rank k a b
local notation "ξ" => dualLabel F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
local notation "O" => Support φ (Nat.factorial N) N ξ
local notation "w" => supportDegree φ (Nat.factorial N) N ξ
local notation "c" => fun o : O => Subtype.val ξ (Subtype.val o)=staircase a

def survivor (o : O) : YoungDiagram := if c o then residual a else staircase b

variable (hab : b<a)

include hab in
theorem complement_degree : (∑o : O,if ¬c o then w o else 0)=k := by
  have hneq := FiniteSourceTwoColourTorusR6.staircase_ne_of_ne (Nat.ne_of_gt hab)
  calc
    _ = ∑o : O,if (ξ).val o.val=staircase b then w o else 0 := by
      apply Finset.sum_congr rfl
      intro o _
      rcases support_shape F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb o with he|he
      · simp only [he,not_true_eq_false,if_false,if_neg hneq]
      · simp only [he,if_pos hneq.symm,if_true]
    _ = k := support_second_colour_degree F L p ψ φ Q hφ hQ k h2kp lam hstable
      a b ha hb (Nat.ne_of_gt hab)

theorem label_staircase (o : O) :
    (ξ).val o.val=staircase (if c o then a else b) := by
  by_cases ho : c o
  · rw [if_pos ho]
    exact ho
  · rw [if_neg ho]
    exact (support_shape F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb o).resolve_left ho

include hab in
theorem sourceParts_eq_large_rows : sourceParts a b k=(largePartition k a b).rowLen := by
  rw [← targetParts_eq_sourceParts hab]
  funext i
  rw [targetParts,residual_transpose_rowLen,staircase_transpose,staircase_rowLen,
    largePartition_rowLen]
  by_cases hi : i+1<a
  · simp only [if_pos hi,Nat.mul_add]
  · have hbi : b ≤ i := by omega
    simp only [if_neg hi,Nat.sub_eq_zero_of_le hbi,Nat.mul_zero,Nat.add_zero]

include hab in
theorem full_allocation (σ : O → YoungDiagram) (hσ : ∀o,σ o≤(ξ).val o.val)
    (hbudget : (∑o,w o*removed ((ξ).val o.val) (σ o))=k)
    (hdom : DominatesParts (weightedTranspose w σ) (largePartition k a b).rowLen) :
    σ=survivor F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb := by
  apply funext
  apply WeightedMixedStaircaseAllocationR6.coloured_allocation w
    (fun o => supportDegree_pos φ (N).factorial N ξ o) c hab
    (support_first_colour_degree F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
      (Nat.ne_of_gt hab))
    (complement_degree F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab) σ
  · intro o
    rw [← label_staircase F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb]
    exact hσ o
  · simpa only [← label_staircase F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb] using hbudget
  · rw [sourceParts_eq_large_rows k a b hab]
    exact hdom

theorem survivor_le (o : O) :
    survivor F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb o≤(ξ).val o.val := by
  rw [label_staircase F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb]
  by_cases ho : c o
  · simp only [survivor,if_pos ho]
    exact residual_le a
  · simp only [survivor,if_neg ho]
    exact le_rfl

theorem survivor_removed (o : O) :
    removed ((ξ).val o.val) (survivor F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb o)=
      if c o then 1 else 0 := by
  rw [label_staircase F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb]
  by_cases ho : c o
  · simp only [survivor,if_pos ho,removed_residual a ha]
  · simp only [survivor,if_neg ho,removed,Finset.sdiff_self,Finset.card_empty]

include hab in
theorem survivor_budget :
    (∑o : O,w o*removed ((ξ).val o.val)
      (survivor F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb o))=k := by
  simp only [survivor_removed,mul_ite,Nat.mul_one,Nat.mul_zero]
  exact support_first_colour_degree F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
    (Nat.ne_of_gt hab)

include hab in
theorem survivor_rows :
    weightedTranspose w (survivor F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb)=
      (largePartition k a b).rowLen := by
  funext i
  have he (o : O) :
      w o*(survivor F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb o).transpose.rowLen i=
        (if c o then w o else 0)*(residual a).transpose.rowLen i+
          (if ¬c o then w o else 0)*(staircase b).transpose.rowLen i := by
    by_cases ho : c o <;> simp [survivor,ho]
  calc
    _ = (∑o : O,if c o then w o else 0)*(residual a).transpose.rowLen i+
        (∑o : O,if ¬c o then w o else 0)*(staircase b).transpose.rowLen i := by
      simp only [weightedTranspose,he,Finset.sum_add_distrib,Finset.sum_mul]
    _ = targetParts a b k i := by
      rw [support_first_colour_degree F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
        (Nat.ne_of_gt hab),complement_degree F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab]
      rfl
    _ = _ := congrFun ((targetParts_eq_sourceParts hab k).trans
      (sourceParts_eq_large_rows k a b hab)) i

include hab in
theorem label_le_large (o : O) : (ξ).val o.val≤staircase a := by
  rcases support_shape F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb o with he|he
  · rw [he]
  · rw [he]
    rintro ⟨i,j⟩ hij
    rw [mem_staircase] at hij ⊢
    omega

theorem weighted_card_balance (σ : O → YoungDiagram) (hσ : ∀o,σ o≤(ξ).val o.val) :
    (∑o,w o*(σ o).card)+(∑o,w o*removed ((ξ).val o.val) (σ o))=
      ∑o,w o*((ξ).val o.val).card := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o _
  rw [← Nat.mul_add,card_add_removed (hσ o)]

include hab in
theorem degree_eq_survivor (σ : O → YoungDiagram) (hσ : ∀o,σ o≤(ξ).val o.val)
    (hbudget : (∑o,w o*removed ((ξ).val o.val) (σ o))=k) :
    (∑o,w o*(σ o).transpose.card)=∑o,w o*
      (survivor F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb o).transpose.card := by
  simp only [PartitionShapeEquivalenceR3.card_transpose]
  have hs := weighted_card_balance F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb σ hσ
  have ht := weighted_card_balance F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb
    (survivor F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb)
    (survivor_le F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb)
  rw [hbudget] at hs
  rw [survivor_budget F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hb hab] at ht
  omega

end Feit.SourceUnequalWeightedAllocationR6
