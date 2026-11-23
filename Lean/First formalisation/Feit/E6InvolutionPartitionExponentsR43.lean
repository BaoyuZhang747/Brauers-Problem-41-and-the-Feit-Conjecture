import Feit.E7IsolatedPartitionCensusR36

/-! The original finite calculation in the E6 involution argument, Step 2.
We reuse the checked cardinality of partitions of six. The explicit list is
shown exhaustive by injectivity and that cardinality, without replaying its
classification proof. The exponent is 15 plus the literal cell contents.
The manuscript's full-twist derivation remains a separate original obligation,
using precise cited seminormal theory. These arithmetic theorems assert neither
that derivation nor its Hecke/character interpretation. -/

noncomputable section
open scoped BigOperators
namespace Feit.E6InvolutionPartitionExponentsR43
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3 FiniteHomogeneousSymmetricR3

def listedRows : Fin 11 → Fin 6 → Fin 7 :=
  ![![6,0,0,0,0,0], ![5,1,0,0,0,0], ![4,2,0,0,0,0],
    ![4,1,1,0,0,0], ![3,3,0,0,0,0], ![3,2,1,0,0,0],
    ![3,1,1,1,0,0], ![2,2,2,0,0,0], ![2,2,1,1,0,0],
    ![2,1,1,1,1,0], ![1,1,1,1,1,1]]

def listedShape (i : Fin 11) : Shapes 6 6 :=
  ⟨listedRows i, by fin_cases i <;> decide⟩

theorem listedShape_injective : Function.Injective listedShape := by
  have h : Function.Injective listedRows := by decide
  intro i j hij
  exact h (congrArg Subtype.val hij)

theorem listedShape_bijective : Function.Bijective listedShape := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨listedShape_injective, ?_⟩
  have hc := Fintype.card_congr (partitionEquiv 6)
  rw [E7IsolatedPartitionCensusR36.partition_six_card] at hc
  simpa using hc.symm

def shapeEquiv : Fin 11 ≃ Shapes 6 6 :=
  Equiv.ofBijective listedShape listedShape_bijective

def diagramEquiv : Fin 11 ≃ PartitionOf 6 :=
  shapeEquiv.trans (partitionEquiv 6)

def shapeExponent (μ : Shapes 6 6) : ℤ :=
  15 + ∑ i : Fin 6, ∑ j ∈ Finset.range (rows μ i), ((j : ℤ) - (i.val : ℤ))

/-- Literal row-by-row sum of cell contents; zero rows add no terms. -/
def partitionExponent (μ : PartitionOf 6) : ℤ :=
  15 + ∑ i : Fin 6, ∑ j ∈ Finset.range (μ.val.rowLen i.val),
    ((j : ℤ) - (i.val : ℤ))

theorem partitionExponent_diagram (μ : Shapes 6 6) :
    partitionExponent (partitionEquiv 6 μ) = shapeExponent μ := by
  simp only [partitionExponent, shapeExponent, partitionEquiv,
    allEquiv_diagram, diagram_rowLen_fin]

def exponentTable : Fin 11 → ℤ := ![30,24,20,18,18,15,12,12,10,6,0]

theorem listed_exponents (i : Fin 11) :
    shapeExponent (listedShape i) = exponentTable i := by
  fin_cases i <;> decide

theorem diagram_exponents (i : Fin 11) :
    partitionExponent (diagramEquiv i) = exponentTable i := by
  change partitionExponent (partitionEquiv 6 (listedShape i)) = _
  rw [partitionExponent_diagram, listed_exponents]

/-- The unique odd exponent belongs to the actual partition (3,2,1). -/
theorem odd_exponent_iff (μ : PartitionOf 6) :
    partitionExponent μ % 2 = 1 ↔ μ = diagramEquiv 5 := by
  obtain ⟨i, rfl⟩ := diagramEquiv.surjective μ
  rw [diagram_exponents, diagramEquiv.injective.eq_iff]
  fin_cases i <;> decide

theorem exponent_nonnegative (μ : PartitionOf 6) : 0 ≤ partitionExponent μ := by
  obtain ⟨i, rfl⟩ := diagramEquiv.surjective μ
  rw [diagram_exponents]
  fin_cases i <;> decide

def labelEquiv : (Fin 11 × Fin 2) ≃ (PartitionOf 6 × Fin 2) :=
  diagramEquiv.prodCongr (Equiv.refl _)

theorem label_card : Fintype.card (PartitionOf 6 × Fin 2) = 22 := by
  rw [Fintype.card_prod, E7IsolatedPartitionCensusR36.partition_six_card,
    Fintype.card_fin]

theorem odd_label_card :
    Fintype.card {x : PartitionOf 6 × Fin 2 // partitionExponent x.1 % 2 = 1} = 2 := by
  classical
  let e : {x : Fin 11 × Fin 2 // exponentTable x.1 % 2 = 1} ≃
      {x : PartitionOf 6 × Fin 2 // partitionExponent x.1 % 2 = 1} :=
    labelEquiv.subtypeEquiv (fun x => by
      change _ ↔ partitionExponent (diagramEquiv x.1) % 2 = 1
      rw [diagram_exponents])
  rw [← Fintype.card_congr e]
  decide

theorem even_label_card :
    Fintype.card {x : PartitionOf 6 × Fin 2 // partitionExponent x.1 % 2 = 0} = 20 := by
  classical
  let e : {x : Fin 11 × Fin 2 // exponentTable x.1 % 2 = 0} ≃
      {x : PartitionOf 6 × Fin 2 // partitionExponent x.1 % 2 = 0} :=
    labelEquiv.subtypeEquiv (fun x => by
      change _ ↔ partitionExponent (diagramEquiv x.1) % 2 = 0
      rw [diagram_exponents])
  rw [← Fintype.card_congr e]
  decide

end Feit.E6InvolutionPartitionExponentsR43
