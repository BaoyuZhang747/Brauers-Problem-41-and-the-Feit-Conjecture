import Feit.SourceLinearStaircaseCharacterR3
import Feit.SourceStaircaseMultiplicityR3
import Feit.SourceLinearStaircaseSelectorR3

/-! The actual linear unipotent staircase selector from the
canonical formula-defined irreducible character. Rationality and the literal
original eta restriction multiplicity are proved from the explicitly supplied
universal published inputs. Neither is an application premise. The exact KL,
perfect/simple-group and finite-cover Brauer hypotheses remain visible. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearUnipotentStaircaseR3
open HallLittlewoodIntegralBasisInputR3 HallLittlewoodSchurTriangularityR3
open GreenCharacterFormulaInputR3 GreenUnipotentRestrictionInputR3
open AllPartitionKostkaMultiplicityInputR3 NilpotentJordanBasisInputR3
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2
open StaircaseInductionRestrictionR3 SourceLinearStaircaseIsotypicR3
open SelectorStabilizerGeometryR2 StandardLinearQuotientGenerationInputR3

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
    (hJordan : NilpotentJordanBasisInput.{0,0})
    (hGL : LinearCharacterFormulaInput h hb hJordan)
    (hres : LinearUnipotentRestrictionInput h hb hJordan)
    (ht : SchurTriangularityInput h) (hm : LinearMultiplicityInput h hb hJordan)
    (K L : Type) [Field K] [Finite K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed L]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (a : ℕ) (ha : 2 ≤ a)

local notation "χ" => SourceLinearStaircaseCharacterR3.character h hb hJordan hGL hres K L a ha

local instance : Nonempty (Fin (χ).realization.dimension) :=
  ⟨⟨0, (χ).realization.degree_pos⟩⟩

local instance : Representation.IsIrreducible (χ).realization.representation :=
  (χ).realization.irreducible

include ht hm

theorem original_multiplicity :
    characterInnerProduct (eta K (uniformLengths 1 a) p : upper K (uniformLengths 1 a) → ℂ)
      ((χ : Ambient K (uniformLengths 1 a) → ℂ) ∘ (upper K (uniformLengths 1 a)).subtype) = 1 :=
  SourceStaircaseMultiplicityR3.linear_original_multiplicity h hb hJordan ht hm K L p a
    (StaircaseDimensionR3.dimension_pos (by omega : 0 < a))
    (GreenFormulaCharactersR3.linearCharacter h hb hJordan hGL K L (dimension a)
      (StaircaseDimensionR3.dimension_pos (by omega : 0 < a)) (partition a))
    (GreenFormulaCharactersR3.linearCharacter_apply h hb hJordan hGL K L (dimension a)
      (StaircaseDimensionR3.dimension_pos (by omega : 0 < a)) (partition a)) χ
    (SourceLinearStaircaseCharacterR3.character_restriction h hb hJordan hGL hres K L a ha)

variable [Group.IsPerfect (Ambient K (uniformLengths 1 a))]
    [IsSimpleGroup (Ambient K (uniformLengths 1 a) ⧸
      Subgroup.center (Ambient K (uniformLengths 1 a)))]
    (hKL : QuotientGenerationInput)

def realization
    (hΩ : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.cover a K χ))
    (hH : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.coverLower a K p χ)) :
    CyclotomicMatchedPairRealization (Ambient K (uniformLengths 1 a))
    (χ).realization (automorphisms χ) :=
  SourceLinearStaircaseSelectorR3.realization a ha K p χ hKL
    (original_multiplicity h hb hJordan hGL hres ht hm K L p a ha)
    (SourceLinearStaircaseCharacterR3.character_field h hb hJordan hGL hres K L a ha) hΩ hH

theorem realization_lower_field
    (hΩ : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.cover a K χ))
    (hH : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.coverLower a K p χ)) :
    (realization h hb hJordan hGL hres ht hm K L p a ha hKL hΩ hH).pair.alpha.field =
      cyclotomicField p :=
  SourceLinearStaircaseSelectorR3.realization_lower_field a ha K p χ hKL
    (original_multiplicity h hb hJordan hGL hres ht hm K L p a ha)
    (SourceLinearStaircaseCharacterR3.character_field h hb hJordan hGL hres K L a ha) hΩ hH

include hKL in
/-- The original subgroup, selected beta and full prescribed automorphism
image are retained. All source-specific character prerequisites are derived. -/
theorem source_selector
    (hΩ : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.cover a K χ))
    (hH : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.coverLower a K p χ)) :
    lower K (uniformLengths 1 a) p < ⊤ ∧
    Representation.IsIrreducible (betaRepresentation K (uniformLengths 1 a) p χ) ∧
    (beta K (uniformLengths 1 a) p χ
      (original_multiplicity h hb hJordan hGL hres ht hm K L p a ha)).field = cyclotomicField p ∧
    ∃ P : CyclotomicMatchedPairRealization (Ambient K (uniformLengths 1 a))
        (χ).realization (automorphisms χ),
      P.pair.alpha.field = cyclotomicField p ∧
      ∃ e : lower K (uniformLengths 1 a) p ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
        (∀ m, P.normalEquiv ⟨(e m).val, (e m).property.1⟩ = m.val) ∧
        (∀ m, P.pair.alpha.character (e m) = beta K (uniformLengths 1 a) p χ
          (original_multiplicity h hb hJordan hGL hres ht hm K L p a ha) m) :=
  SourceLinearStaircaseSelectorR3.conditional_source_selector a ha K p χ hKL
    (original_multiplicity h hb hJordan hGL hres ht hm K L p a ha)
    (SourceLinearStaircaseCharacterR3.character_field h hb hJordan hGL hres K L a ha) hΩ hH

end Feit.SourceLinearUnipotentStaircaseR3
