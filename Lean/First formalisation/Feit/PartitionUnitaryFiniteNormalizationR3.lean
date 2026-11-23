import Feit.PartitionUnitaryInducedFamilyR3

/-! Actual degree and finite multiplicity normalization for the constructed
all-partition unitary induced family. These follow from the proved finite
induction formula; they are not additional published inputs. -/

noncomputable section
namespace Feit.PartitionUnitaryFiniteNormalizationR3
open PartitionJordanStringsR3 CenteredStandardUnitaryGroupR3 PartitionUnitaryInducedFamilyR3
open CenteredJordanSumR2 MatrixWeightTracePairingR2

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (n : ℕ) (μ : PartitionOf n)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

local instance : Fintype (standardGU F K hquad n) := Fintype.ofFinite _

theorem values_one : values F K hquad n μ p 1 =
    ((upperImage F K hquad n μ).index : ℂ) *
      (Nat.card F ^ (Module.finrank K (grade K (weights (lengths μ.val)) 1) / 2) : ℂ) := by
  rw [values_eq_induced, ← inducedCharacterFunctionOver_complex_eq,
    inducedCharacterFunctionOver_one_eq_index_mul, Irr.apply_one, inducingEta_degree,
    Nat.cast_pow]

/-- The genuine equivariant-function vector space underlying induction. -/
abbrev Space := Representation.coindV (upperImage F K hquad n μ).subtype
  (inducingEta F K hquad n μ p).realization.representation

theorem space_finrank : Module.finrank ℂ (Space F K hquad n μ p) =
    (upperImage F K hquad n μ).index *
      Nat.card F ^ (Module.finrank K (grade K (weights (lengths μ.val)) 1) / 2) := by
  have h : (Module.finrank ℂ (Space F K hquad n μ p) : ℂ) =
      ((upperImage F K hquad n μ).index : ℂ) *
        (Nat.card F ^ (Module.finrank K (grade K (weights (lengths μ.val)) 1) / 2) : ℂ) := by
    rw [← Representation.char_one (representation F K hquad n μ p),
      representation_character, values_one]
  exact_mod_cast h

/-- The multiplicity is paired directly with the constructed normalized
U2 induction. No free Gamma function or inducing character is supplied. -/
theorem coefficient_normalized (χ : Irr (standardGU F K hquad n)) :
    (family F K hquad n μ p χ : ℂ) =
      characterInnerProduct (χ : standardGU F K hquad n → ℂ)
        (fun g => (Nat.card F ^
            (Module.finrank K (grade K (weights (lengths μ.val)) 1) / 2) : ℂ)⁻¹ *
          inducedCharacterFunction (normalImage F K hquad n μ)
            (fun u => (inducingTheta F K hquad n μ p u : ℂ)) g) := by
  rw [family_coefficient_pairing]
  congr 1
  exact funext (values_normalized F K hquad n μ p)

end Feit.PartitionUnitaryFiniteNormalizationR3
