import Feit.SourceUnequalAllocationShapesR6

/-! The actual remaining unequal scalar fiber has dimension n-k, where
n is the original full row-sum rank. This derives the dimension from the
same shortest string and its complement, not an auxiliary shape premise.
Source: unequal_staircases.tex 251--258 and 282--289. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUnequalFiberDimensionsR6
open SourceUniformAllocationShapesR6 CenteredScalarFiberCoordinatesR5
open CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3

variable (k a b : ℕ) (ha : 0<a) (hab : b<a)
  (c : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha)))
  (hc0 : c.val=0)

include hab hc0 in
theorem remaining_degree_add :
    k + (∑ s, fiberLengths (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c s) =
      FiniteSourceTwoColourTorusR6.rank k a b := by
  letI : Fintype {s : Fin a // s=shortest a ha} := Subtype.fintype _
  haveI : Subsingleton {s : Fin a // s=shortest a ha} :=
    ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
  have hchosen : (∑ s : {s : Fin a // s=shortest a ha},
      OrdinaryUnequalLengthsR6.lengths k a b s.val) = k := by
    rw [Fintype.sum_subsingleton _ ⟨shortest a ha,rfl⟩]
    exact SourceUnequalAllocationShapesR6.shortest_length k a b ha hab
  have hremaining := (remainingStringsEquiv (OrdinaryUnequalLengthsR6.lengths k a b)
    (shortest a ha) c hc0).sum_comp
      (fiberLengths (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c)
  change (∑ s : Remaining (shortest a ha), OrdinaryUnequalLengthsR6.lengths k a b s.val) =
    (∑ s, fiberLengths (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c s) at hremaining
  have htotal :
      (∑ s : {s : Fin a // s=shortest a ha}, OrdinaryUnequalLengthsR6.lengths k a b s.val) +
      (∑ s : Remaining (shortest a ha), OrdinaryUnequalLengthsR6.lengths k a b s.val) =
      ∑ s, OrdinaryUnequalLengthsR6.lengths k a b s :=
    Fintype.sum_subtype_add_sum_subtype
      (fun s : Fin a => s=shortest a ha) (OrdinaryUnequalLengthsR6.lengths k a b)
  rw [hchosen, hremaining, OrdinaryUnequalLengthsR6.sum_lengths_rank k a b (Nat.le_of_lt hab)] at htotal
  exact htotal

include hab hc0 in
theorem remaining_degree :
    (∑ s, fiberLengths (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c s) =
      FiniteSourceTwoColourTorusR6.rank k a b - k := by
  have h := remaining_degree_add k a b ha hab c hc0
  omega

include hab hc0 in
theorem remaining_degree_le :
    (∑ s, fiberLengths (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c s) ≤
      FiniteSourceTwoColourTorusR6.rank k a b := by
  have h := remaining_degree_add k a b ha hab c hc0
  omega

include hab hc0 in
theorem largePartition_card (hk : 0<k) :
    (SourceUnequalAllocationShapesR6.largePartition k a b).card =
      FiniteSourceTwoColourTorusR6.rank k a b - k := by
  rw [← SourceUnequalAllocationShapesR6.remaining_partition k a b hk ha c hc0]
  rw [CenteredFactorPartitionR6.shape_card
    (fiberLengths (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c)
    (fun s => OrdinaryUnequalLengthsR6.lengths_pos k a b hk s.val)]
  exact remaining_degree k a b ha hab c hc0

end Feit.SourceUnequalFiberDimensionsR6
