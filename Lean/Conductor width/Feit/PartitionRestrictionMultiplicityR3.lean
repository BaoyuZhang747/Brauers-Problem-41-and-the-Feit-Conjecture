import Feit.StandardLinearRestrictionPairingR3
import Feit.StandardUnitaryRestrictionPairingR3
import Feit.PartitionLinearInducedFamilyR3
import Feit.PartitionUnitaryInducedFamilyR3

/-! Actual coefficients of the constructed all-partition GL/GU families are
the literal eta restriction multiplicities in the corresponding SL/SU model.
These are equalities for arbitrary actual irreducible rho and its prescribed
irreducible restriction chi. They neither identify rho with a literature label
nor prove that any coefficient is one. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.PartitionRestrictionMultiplicityR3
open PartitionJordanStringsR3 CenteredJordanSumR2

theorem linear (K : Type) [Field K] [Finite K] (n : ℕ) (μ : PartitionOf n)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (ρ : Irr (StandardLinearInductionR3.generalLinear K n))
    (χ : Irr (Matrix.SpecialLinearGroup (Index (lengths μ.val)) K))
    (hχ : ∀ g, χ g = ρ (StandardLinearRestrictionPairingR3.specialInclusion K
      (lengths μ.val) n (sum_lengths_of_card μ.val μ.property) g)) :
    (PartitionLinearInducedFamilyR3.family K n μ p ρ : ℂ) =
      characterInnerProduct (CenteredLinearEmbeddedPairR3.embeddedEta K (lengths μ.val) p)
        ((χ : Matrix.SpecialLinearGroup (Index (lengths μ.val)) K → ℂ) ∘
          (CenteredLinearEmbeddedPairR3.embeddedUpper K (lengths μ.val)).subtype) := by
  let : Fintype (StandardLinearInductionR3.generalLinear K n) := Fintype.ofFinite _
  rw [PartitionLinearInducedFamilyR3.family_coefficient_pairing, characterInnerProduct_comm]
  exact StandardLinearRestrictionPairingR3.restriction_pairing_irr K (lengths μ.val) n
    (sum_lengths_of_card μ.val μ.property) p ρ χ hχ

local instance unitary_finite (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (n : ℕ) :
    Finite (CenteredStandardSpecialUnitaryR3.standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem unitary (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (n : ℕ) (μ : PartitionOf n)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (ρ : Irr (CenteredStandardUnitaryGroupR3.standardGU F K hquad n))
    (χ : Irr (CenteredStandardSpecialUnitaryR3.standardSU F K hquad
      (∑ s, lengths μ.val s)))
    (hχ : ∀ g, χ g = ρ (StandardUnitaryRestrictionPairingR3.specialInclusion F K hquad
      (lengths μ.val) n (sum_lengths_of_card μ.val μ.property) g)) :
    (PartitionUnitaryInducedFamilyR3.family F K hquad n μ p ρ : ℂ) =
      characterInnerProduct (CenteredStandardSpecialUnitaryR3.upperEta F K hquad (lengths μ.val) p)
        ((χ : CenteredStandardSpecialUnitaryR3.standardSU F K hquad
          (∑ s, lengths μ.val s) → ℂ) ∘
          (CenteredStandardSpecialUnitaryR3.upperImage F K hquad (lengths μ.val)).subtype) := by
  let : Fintype (CenteredStandardUnitaryGroupR3.standardGU F K hquad n) := Fintype.ofFinite _
  rw [PartitionUnitaryInducedFamilyR3.family_coefficient_pairing, characterInnerProduct_comm]
  exact StandardUnitaryRestrictionPairingR3.restriction_pairing_irr F K hquad (lengths μ.val) n
    (sum_lengths_of_card μ.val μ.property) p ρ χ hχ

end Feit.PartitionRestrictionMultiplicityR3
