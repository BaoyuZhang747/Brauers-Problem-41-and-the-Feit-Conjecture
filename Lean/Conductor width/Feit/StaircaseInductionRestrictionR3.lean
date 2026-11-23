import Feit.StandardLinearStringInductionR3
import Feit.StandardUnitaryStringInductionR3
import Feit.PartitionRestrictionMultiplicityR3
import Feit.StaircasePartitionModelR3

/-! The actual staircase partition family is the induction of the original
literal strings a,a-1,...,1. Its coefficient against actual rho is the exact
original selector-eta restriction pairing. Character labeling, irreducibility
of a particular restriction, and a value of one remain separate obligations. -/

noncomputable section
namespace Feit.StaircaseInductionRestrictionR3
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2
open StaircaseYoungDiagramsR2 StaircasePartitionModelR3 PartitionJordanStringsR3

def dimension (a : ℕ) : ℕ := ∑ i, uniformLengths 1 a i

theorem staircase_card (a : ℕ) : (staircase a).card = dimension a := by
  rw [← sum_lengths]
  exact Fintype.sum_equiv (rowEquiv a) _ _ (row_lengths a)

def partition (a : ℕ) : PartitionOf (dimension a) := ⟨staircase a, staircase_card a⟩

theorem linear_values (a : ℕ) (K : Type) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (g : StandardLinearInductionR3.generalLinear K (dimension a)) :
    PartitionLinearInducedFamilyR3.values K (dimension a) (partition a) p g =
      StandardLinearInductionR3.induced K (uniformLengths 1 a) (dimension a) rfl p g :=
  (StandardLinearStringInductionR3.induced_eq K (uniformLengths 1 a) (lengths (staircase a))
    (rowEquiv a) (row_lengths a) (dimension a) rfl
    (sum_lengths_of_card (staircase a) (staircase_card a)) p g).symm

theorem linear_coefficient (a : ℕ) (K : Type) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (ρ : Irr (StandardLinearInductionR3.generalLinear K (dimension a)))
    (χ : Irr (Matrix.SpecialLinearGroup (Index (uniformLengths 1 a)) K))
    (hχ : ∀ g, χ g = ρ (StandardLinearRestrictionPairingR3.specialInclusion K
      (uniformLengths 1 a) (dimension a) rfl g)) :
    (PartitionLinearInducedFamilyR3.family K (dimension a) (partition a) p ρ : ℂ) =
      characterInnerProduct (CenteredLinearEmbeddedPairR3.embeddedEta K (uniformLengths 1 a) p)
        ((χ : Matrix.SpecialLinearGroup (Index (uniformLengths 1 a)) K → ℂ) ∘
          (CenteredLinearEmbeddedPairR3.embeddedUpper K (uniformLengths 1 a)).subtype) := by
  let : Fintype (StandardLinearInductionR3.generalLinear K (dimension a)) := Fintype.ofFinite _
  rw [PartitionLinearInducedFamilyR3.family_coefficient_pairing]
  rw [show PartitionLinearInducedFamilyR3.values K (dimension a) (partition a) p =
      StandardLinearInductionR3.induced K (uniformLengths 1 a) (dimension a) rfl p from
    funext (linear_values a K p), characterInnerProduct_comm]
  exact StandardLinearRestrictionPairingR3.restriction_pairing_irr K (uniformLengths 1 a)
    (dimension a) rfl p ρ χ hχ

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

local instance (n : ℕ) : Finite (CenteredStandardSpecialUnitaryR3.standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem unitary_values (a : ℕ) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (g : CenteredStandardUnitaryGroupR3.standardGU F K hquad (dimension a)) :
    PartitionUnitaryInducedFamilyR3.values F K hquad (dimension a) (partition a) p g =
      StandardUnitaryInductionR3.induced F K hquad (uniformLengths 1 a) (dimension a) rfl p g :=
  (StandardUnitaryStringInductionR3.induced_eq F K hquad (uniformLengths 1 a)
    (lengths (staircase a)) (rowEquiv a) (row_lengths a) (dimension a) rfl
    (sum_lengths_of_card (staircase a) (staircase_card a)) p g).symm

theorem unitary_coefficient (a : ℕ) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (ρ : Irr (CenteredStandardUnitaryGroupR3.standardGU F K hquad (dimension a)))
    (χ : Irr (CenteredStandardSpecialUnitaryR3.standardSU F K hquad (dimension a)))
    (hχ : ∀ g, χ g = ρ (CenteredStandardSpecialUnitaryR3.toGU F K hquad _ g)) :
    (PartitionUnitaryInducedFamilyR3.family F K hquad (dimension a) (partition a) p ρ : ℂ) =
      characterInnerProduct
        (CenteredStandardSpecialUnitaryR3.upperEta F K hquad (uniformLengths 1 a) p)
        ((χ : CenteredStandardSpecialUnitaryR3.standardSU F K hquad (dimension a) → ℂ) ∘
          (CenteredStandardSpecialUnitaryR3.upperImage F K hquad (uniformLengths 1 a)).subtype) := by
  let : Fintype (CenteredStandardUnitaryGroupR3.standardGU F K hquad (dimension a)) := Fintype.ofFinite _
  rw [PartitionUnitaryInducedFamilyR3.family_coefficient_pairing]
  rw [show PartitionUnitaryInducedFamilyR3.values F K hquad (dimension a) (partition a) p =
      StandardUnitaryInductionR3.induced F K hquad (uniformLengths 1 a) (dimension a) rfl p from
    funext (unitary_values F K hquad a p), characterInnerProduct_comm]
  exact StandardUnitaryRestrictionPairingR3.same_size_pairing_irr F K hquad
    (uniformLengths 1 a) p ρ χ hχ

end Feit.StaircaseInductionRestrictionR3
