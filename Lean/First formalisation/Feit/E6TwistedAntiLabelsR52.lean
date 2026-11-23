import Feit.E8InvertedSplitClassicalLabelsR50

/-! Exact label arithmetic for the two exceptional twisted E6 series.
The small partition counts are reused checked constants. The identification
of these labels with the same original characters and their Hecke action is
a separate precise source/application obligation. No group census is assumed
as a premise of any theorem below. -/

noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.E6TwistedAntiLabelsR52
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3
  FiniteHomogeneousSymmetricR3 E8InvertedSplitClassicalLabelsR50

/-- Ordered bipartitions of total weight four, in all five weight positions. -/
abbrev B4Labels := (PartitionOf 0 × PartitionOf 4) ⊕
  (PartitionOf 1 × PartitionOf 3) ⊕ (PartitionOf 2 × PartitionOf 2) ⊕
  (PartitionOf 3 × PartitionOf 1) ⊕ (PartitionOf 4 × PartitionOf 0)

theorem b4_labels_card : Fintype.card B4Labels = 20 := by
  simp only [B4Labels, Fintype.card_sum, Fintype.card_prod,
    partition_zero_card, partition_1_card, partition_2_card,
    E7IsolatedPartitionCensusR36.partition_three_card, partition_4_card]

abbrev SplitLabels := PartitionOf 4 × Fin 2
abbrev TwistedLabels := PartitionOf 4 × (Fin 2 × Fin 2)

theorem split_labels_card : Fintype.card SplitLabels = 10 := by
  simp only [SplitLabels, Fintype.card_prod, partition_4_card, Fintype.card_fin]

theorem twisted_labels_card : Fintype.card TwistedLabels = 20 := by
  simp only [TwistedLabels, Fintype.card_prod, partition_4_card, Fintype.card_fin]

def listedRows : Fin 5 → Fin 4 → Fin 5 :=
  ![![4,0,0,0], ![3,1,0,0], ![2,2,0,0], ![2,1,1,0], ![1,1,1,1]]

def listedShape (i : Fin 5) : Shapes 4 4 :=
  ⟨listedRows i, by fin_cases i <;> decide⟩

theorem listedShape_injective : Function.Injective listedShape := by
  have h : Function.Injective listedRows := by decide
  intro i j hij
  exact h (congrArg Subtype.val hij)

theorem listedShape_bijective : Function.Bijective listedShape := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨listedShape_injective, ?_⟩
  have hc := Fintype.card_congr (partitionEquiv 4)
  rw [partition_4_card] at hc
  simpa using hc.symm

def shapeEquiv : Fin 5 ≃ Shapes 4 4 :=
  Equiv.ofBijective listedShape listedShape_bijective

def diagramEquiv : Fin 5 ≃ PartitionOf 4 :=
  shapeEquiv.trans (partitionEquiv 4)

def shapeExponent (μ : Shapes 4 4) : ℤ :=
  6 + ∑ i : Fin 4, ∑ j ∈ Finset.range (rows μ i), ((j : ℤ) - (i.val : ℤ))

/-- Six plus the literal sum of cell contents in the actual partition. -/
def partitionExponent (μ : PartitionOf 4) : ℤ :=
  6 + ∑ i : Fin 4, ∑ j ∈ Finset.range (μ.val.rowLen i.val),
    ((j : ℤ) - (i.val : ℤ))

theorem partitionExponent_diagram (μ : Shapes 4 4) :
    partitionExponent (partitionEquiv 4 μ) = shapeExponent μ := by
  simp only [partitionExponent, shapeExponent, partitionEquiv,
    allEquiv_diagram, diagram_rowLen_fin]

def exponentTable : Fin 5 → ℤ := ![12,8,6,4,0]

theorem listed_exponents (i : Fin 5) :
    shapeExponent (listedShape i) = exponentTable i := by
  fin_cases i <;> decide

theorem diagram_exponents (i : Fin 5) :
    partitionExponent (diagramEquiv i) = exponentTable i := by
  change partitionExponent (partitionEquiv 4 (listedShape i)) = _
  rw [partitionExponent_diagram, listed_exponents]

theorem exponent_even (μ : PartitionOf 4) : Even (partitionExponent μ) := by
  obtain ⟨i, rfl⟩ := diagramEquiv.surjective μ
  rw [diagram_exponents]
  fin_cases i <;> decide

theorem exponent_nonnegative (μ : PartitionOf 4) : 0 ≤ partitionExponent μ := by
  obtain ⟨i, rfl⟩ := diagramEquiv.surjective μ
  rw [diagram_exponents]
  fin_cases i <;> decide

def swapLabel (x : TwistedLabels) : TwistedLabels := (x.1, x.2.2, x.2.1)

theorem swapLabel_involutive : Function.Involutive swapLabel := by
  intro x
  rfl

theorem swapLabel_fixed_iff (x : TwistedLabels) :
    swapLabel x = x ↔ x.2.1 = x.2.2 := by
  constructor
  · intro h
    exact (congrArg (fun z : TwistedLabels => z.2.1) h).symm
  · intro h
    exact Prod.ext rfl (Prod.ext h.symm h)

def twistedLabelEquiv : (Fin 5 × (Fin 2 × Fin 2)) ≃ TwistedLabels :=
  diagramEquiv.prodCongr (Equiv.refl _)

theorem equal_label_card :
    Fintype.card {x : TwistedLabels // x.2.1 = x.2.2} = 10 := by
  classical
  let e : {x : Fin 5 × (Fin 2 × Fin 2) // x.2.1 = x.2.2} ≃
      {x : TwistedLabels // x.2.1 = x.2.2} :=
    twistedLabelEquiv.subtypeEquiv (fun _ => Iff.rfl)
  rw [← Fintype.card_congr e]
  decide

theorem unequal_label_card :
    Fintype.card {x : TwistedLabels // x.2.1 ≠ x.2.2} = 10 := by
  classical
  let e : {x : Fin 5 × (Fin 2 × Fin 2) // x.2.1 ≠ x.2.2} ≃
      {x : TwistedLabels // x.2.1 ≠ x.2.2} :=
    twistedLabelEquiv.subtypeEquiv (fun _ => Iff.rfl)
  rw [← Fintype.card_congr e]
  decide

theorem unequal_label_not_fixed (x : TwistedLabels) (h : x.2.1 ≠ x.2.2) :
    swapLabel x ≠ x := by
  exact fun e => h ((swapLabel_fixed_iff x).mp e)

end Feit.E6TwistedAntiLabelsR52
