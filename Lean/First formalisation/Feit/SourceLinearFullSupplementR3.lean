import Feit.StandardLinearGenerationR3
import Feit.SourceLinearDimensionR3
import Feit.CharacterPairSupplementR3
import Feit.SourceLinearGeneratedSupplementR3

/-! The full actual linear automorphism pair supplement for the descending
unipotent staircase, conditional on the separately reviewed universal KL
quotient-generation input. The original embedded eta and the original
ambient irreducible chi are retained. Actual perfectness and simplicity
of the actual central quotient are explicit source hypotheses; the
matrix-dimension bound is proved from a>=2.

This supplies the selector's literal product hypothesis, not its remaining
representation, multiplicity or final matched-pair conclusions. -/

noncomputable section
namespace Feit.SourceLinearFullSupplementR3
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2
open CenteredLinearEmbeddedPairR3 SourceLinearGeneratedSupplementR3
open StandardLinearQuotientGenerationInputR3

variable (hKL : QuotientGenerationInput) (a : ℕ) (ha : 2 ≤ a)
    (K : Type) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    [Group.IsPerfect (SourceLinearGeneratedSupplementR3.Group a K)]
    [IsSimpleGroup (centralQuotient K (Index (uniformLengths 1 a)))]

include hKL ha

theorem standard_eq_top : standard a K p = ⊤ :=
  StandardLinearGenerationR3.generated_eq_top hKL p K (Index (uniformLengths 1 a))
    (SourceLinearDimensionR3.three_le_card a ha)

theorem full_innerProduct : SelectorAutomorphismGeometryR2.InnerProduct
    (⊤ : Subgroup (MulAut (SourceLinearGeneratedSupplementR3.Group a K))) (actualPair a K p) := by
  have h := SourceLinearGeneratedSupplementR3.innerProduct a ha K p
  rw [standard_eq_top hKL a ha K p] at h
  exact h

theorem exists_inner_pair_factor (α : MulAut (SourceLinearGeneratedSupplementR3.Group a K)) :
    ∃ n : SourceLinearGeneratedSupplementR3.Group a K, ∃ β : actualPair a K p,
      α = MulAut.conj n * β.val :=
  full_innerProduct hKL a ha K p ⟨α, Subgroup.mem_top _⟩

/-- The original chi is fixed by both its given automorphism and every
inner automorphism. Hence the pair-preserving residual fixes chi too. -/
theorem character_innerProduct (χ : Irr (SourceLinearGeneratedSupplementR3.Group a K)) :
    SelectorAutomorphismGeometryR2.InnerProduct (SelectorStabilizerGeometryR2.automorphisms χ)
      (SelectorStabilizerGeometryR2.lowerAutomorphisms χ
        (embeddedUpper K (uniformLengths 1 a)) (embeddedEta K (uniformLengths 1 a) p)) :=
  CharacterPairSupplementR3.character_innerProduct
    (embeddedUpper K (uniformLengths 1 a)) (embeddedEta K (uniformLengths 1 a) p)
    (full_innerProduct hKL a ha K p) χ

theorem character_normal_sup_lower (χ : Irr (SourceLinearGeneratedSupplementR3.Group a K)) :
    SelectorAutomorphismGeometryR2.normal (SelectorStabilizerGeometryR2.automorphisms χ) ⊔
      SelectorAutomorphismGeometryR2.lower (SelectorStabilizerGeometryR2.automorphisms χ)
        (SelectorStabilizerGeometryR2.lowerAutomorphisms χ
          (embeddedUpper K (uniformLengths 1 a)) (embeddedEta K (uniformLengths 1 a) p)) = ⊤ :=
  CharacterPairSupplementR3.character_normal_sup_lower
    (embeddedUpper K (uniformLengths 1 a)) (embeddedEta K (uniformLengths 1 a) p)
    (full_innerProduct hKL a ha K p) χ

end Feit.SourceLinearFullSupplementR3
