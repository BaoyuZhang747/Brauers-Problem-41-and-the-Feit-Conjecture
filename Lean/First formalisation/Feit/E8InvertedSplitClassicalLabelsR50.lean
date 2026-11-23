import Feit.E7OddConnectedInvolutionSeriesR39

/-! The normalized unequal-weight bipartition labels for W(D5), and the
partition labels for W(A3). All five small partition counts are exact aliases
of already checked constants; no partition census is replayed. Their private
names are pinned by the actual R39 .ilean inventory. The original Weyl/HC
classification and its attachment to the same constituent remain source inputs. -/
noncomputable section
set_option Elab.async false

run_cmd Lean.Elab.Command.liftTermElabM do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Kernel checking must remain enabled"
  for suffix in ["partition_zero_card", "partition_1_card", "partition_2_card",
      "partition_4_card", "partition_5_card"] do
    let originalName := Lean.Name.str (Lean.Name.str (Lean.Name.str
      (Lean.Name.num `_private.Feit.E7OddConnectedInvolutionSeriesR39 0) "Feit")
      "E7OddConnectedInvolutionSeriesR39") suffix
    let aliasName := Lean.Name.str `Feit.E8InvertedSplitClassicalLabelsR50 suffix
    let .thmInfo original ← Lean.getConstInfo originalName
      | throwError "Expected the inventoried checked partition theorem"
    let value := Lean.mkConst originalName (original.levelParams.map Lean.Level.param)
    Lean.addDecl (.thmDecl {
      name := aliasName
      levelParams := original.levelParams
      type := original.type
      value := value
    }) (forceExpose := true)
    let .thmInfo reused ← Lean.getConstInfo aliasName
      | throwError "Expected an exact theorem alias"
    unless reused.levelParams == original.levelParams && reused.type == original.type do
      throwError "The alias changed the exact original telescope"
    unless reused.value == value do
      throwError "The alias is not exactly the original checked theorem constant"

namespace Feit.E8InvertedSplitClassicalLabelsR50
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3
  E7IsolatedPartitionCensusR36

/-- For total weight five the smaller weight is uniquely zero, one or two;
there is no equal-weight or degenerate pair. -/
theorem weight_normalization (a b : ℕ) (h : a + b = 5) (hle : a ≤ b) :
    (a = 0 ∧ b = 5) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3) := by
  omega

abbrev D5Labels := (PartitionOf 0 × PartitionOf 5) ⊕
  ((PartitionOf 1 × PartitionOf 4) ⊕ (PartitionOf 2 × PartitionOf 3))

abbrev A3Labels := PartitionOf 4

theorem d5_labels_card : Nat.card D5Labels = 18 := by
  rw [Nat.card_eq_fintype_card]
  simp only [D5Labels, Fintype.card_sum, Fintype.card_prod,
    partition_zero_card, partition_1_card, partition_2_card,
    partition_three_card, partition_4_card, partition_5_card]

theorem a3_labels_card : Nat.card A3Labels = 5 := by
  rw [Nat.card_eq_fintype_card]
  exact partition_4_card

theorem d5_a3_labels_card : Nat.card (D5Labels × A3Labels) = 90 := by
  rw [Nat.card_prod, d5_labels_card, a3_labels_card]

set_option pp.maxSteps 20000 in
#check d5_labels_card
#check a3_labels_card
#check d5_a3_labels_card
end Feit.E8InvertedSplitClassicalLabelsR50
