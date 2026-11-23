import Feit.SourceUnequalDualSupportR6
import Feit.SourceCovectorPartitionStatisticsR6

/-! Any genuine shape representatives of the original unequal dual labels
have the proved weighted row-sum covector. This connects the actual omega
product's shape representatives to the original centered strings without
assuming a target partition or coefficient. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnequalWeightedCovectorR6
open FiniteTorusCharacterFourierR3 OrdinaryUniformRootCosetR6
open FiniteSourceTwoColourTorusR6 FiniteDualSupportAdamsR6
open FiniteHomogeneousSymmetricR3 FiniteSchurMonomialSupportR6
open PartitionShapeEquivalenceR3 SourceUnequalDualSupportR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀x,φ x=x^Q) (hQ : (Q:L)=0)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p)
  (lam : Lˣ) (hstable : Stable φ k lam) (a b : ℕ) (ha : 0<a) (hbpos : 0<b)
  [Finite (fixedTorus φ (rank k a b).factorial)]
  (n : ℕ) (hn : a≤n) (hba : b≤a)

local notation "N" => rank k a b
local notation "label" => dualLabel F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hbpos
local notation "weight" => supportDegree φ (Nat.factorial N) N label

variable (nu : (o : Support φ (Nat.factorial (rank k a b)) (rank k a b)
    (dualLabel F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hbpos)) →
    Shapes n ((dualLabel F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hbpos).val o.val).card)
  (hnu : ∀o, diagram (nu o)=(dualLabel F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hbpos).val o.val)

include hn hba hnu in
theorem weighted_diagram :
    diagram (weightedShape weight (fun o => ((label).val o.val).card) nu) =
      SourceUnequalNilpotentPartitionR6.unequalPartition k a b := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen,YoungDiagram.mem_iff_lt_rowLen,
    diagram_rowLen,SourceUnequalNilpotentPartitionR6.unequalPartition_rowLen k a b hba]
  by_cases hi : i<n
  · rw [dif_pos hi]
    have hr (o : Support φ (N).factorial N label) : rows (nu o) ⟨i,hi⟩=((label).val o.val).rowLen i := by
      exact (diagram_rowLen_fin (nu o) ⟨i,hi⟩).symm.trans
        (congrArg (fun d : YoungDiagram => d.rowLen i) (hnu o))
    simp only [weightedShape_rows,hr]
    rw [support_rows_sum F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hbpos]
  · rw [dif_neg hi,Nat.sub_eq_zero_of_le (hn.trans (Nat.le_of_not_gt hi)),
      Nat.sub_eq_zero_of_le (hba.trans (hn.trans (Nat.le_of_not_gt hi))),Nat.add_zero,Nat.mul_zero]

include hn hba hnu in
theorem weighted_covector :
    diagram (weightedShape weight (fun o => ((label).val o.val).card) nu) =
      CenteredFactorPartitionR6.shape (OrdinaryUnequalLengthsR6.lengths k a b) := by
  rw [weighted_diagram F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hbpos n hn hba nu hnu,
    SourceCovectorPartitionStatisticsR6.unequal_shape k a b (NeZero.pos k) hba]

end Feit.SourceUnequalWeightedCovectorR6
