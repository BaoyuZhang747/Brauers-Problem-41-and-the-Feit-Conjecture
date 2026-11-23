import Feit.StandardUnitaryFullPairSupplementR3
import Feit.SourceLinearDimensionR3

/-! The literal descending unipotent staircase a,a-1,...,1 in standard SU.
The matrix dimension, positivity and length-one conditions are derived from
a>=2. Only the reviewed universal KL input is used for automorphism generation.
This proves the actual original U1/eta pair and original-character stabilizer
supplements; no character rationality or restriction multiplicity is asserted. -/

noncomputable section
namespace Feit.SourceUnitaryFullSupplementR3
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2
open CenteredStandardSpecialUnitaryR3 StandardUnitaryQuotientGenerationInputR3

variable (a : ℕ) (ha : 2 ≤ a)

include ha in
theorem three_le_dimension : 3 ≤ ∑ i, uniformLengths 1 a i := by
  simpa only [Index, Fintype.card_sigma, Fintype.card_fin] using
    SourceLinearDimensionR3.three_le_card a ha

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

abbrev Ambient := standardSU F K hquad (∑ i, uniformLengths 1 a i)
abbrev upper := upperImage F K hquad (uniformLengths 1 a)

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

abbrev eta := upperEta F K hquad (uniformLengths 1 a) p
abbrev actualPair := CenteredStandardUnitaryPairR3.pair F K hquad (uniformLengths 1 a) p

variable (hKL : QuotientGenerationInput)
    [Group.IsPerfect (Ambient a F K hquad)]
    [IsSimpleGroup (centralQuotient F K hquad (∑ i, uniformLengths 1 a i))]

include ha hKL in
theorem full_innerProduct : SelectorAutomorphismGeometryR2.InnerProduct
    (⊤ : Subgroup (MulAut (Ambient a F K hquad))) (actualPair a F K hquad p) :=
  StandardUnitaryFullPairSupplementR3.full_innerProduct hKL F K hquad (uniformLengths 1 a)
    (three_le_dimension a ha) (SourceLinearGraphCharactersR3.lengths_positive a)
    (SourceLinearGraphCharactersR3.lastString a ha)
    (SourceLinearGraphCharactersR3.lastString_length a ha) p

include ha hKL in
theorem exists_inner_pair_factor (α : MulAut (Ambient a F K hquad)) :
    ∃ n : Ambient a F K hquad, ∃ β : actualPair a F K hquad p,
      α = MulAut.conj n * β.val :=
  full_innerProduct a ha F K hquad p hKL ⟨α, Subgroup.mem_top _⟩

include ha hKL in
theorem character_innerProduct (χ : Irr (Ambient a F K hquad)) :
    SelectorAutomorphismGeometryR2.InnerProduct
      (SelectorStabilizerGeometryR2.automorphisms χ)
      (SelectorStabilizerGeometryR2.lowerAutomorphisms χ
        (upper a F K hquad) (eta a F K hquad p)) :=
  CharacterPairSupplementR3.character_innerProduct (upper a F K hquad) (eta a F K hquad p)
    (full_innerProduct a ha F K hquad p hKL) χ

include ha hKL in
theorem character_normal_sup_lower (χ : Irr (Ambient a F K hquad)) :
    SelectorAutomorphismGeometryR2.normal (SelectorStabilizerGeometryR2.automorphisms χ) ⊔
      SelectorAutomorphismGeometryR2.lower (SelectorStabilizerGeometryR2.automorphisms χ)
        (SelectorStabilizerGeometryR2.lowerAutomorphisms χ
          (upper a F K hquad) (eta a F K hquad p)) = ⊤ :=
  CharacterPairSupplementR3.character_normal_sup_lower (upper a F K hquad) (eta a F K hquad p)
    (full_innerProduct a ha F K hquad p hKL) χ

end Feit.SourceUnitaryFullSupplementR3
