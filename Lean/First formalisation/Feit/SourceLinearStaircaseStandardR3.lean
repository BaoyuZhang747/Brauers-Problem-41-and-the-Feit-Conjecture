import Feit.SourceLinearUnipotentStaircaseR3
import Feit.GreenFormulaClosureCharactersR3
import Feit.SelectorRealizationCoordinatesR3

/-! The linear staircase selector in canonical standard matrix coordinates.
The ambient algebraic closure and the original irreducible character are
constructed. The existing original-coordinate selector is transported through
the actual special-linear reindexing; its full character automorphism image,
finite cover, lower representation and cyclotomic field are retained.
Only the explicit general published inputs, group hypotheses and Brauer
realization inputs from the source assembly remain as hypotheses. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearStaircaseStandardR3
open HallLittlewoodIntegralBasisInputR3 HallLittlewoodSchurTriangularityR3
open GreenCharacterFormulaInputR3 GreenUnipotentRestrictionInputR3
open AllPartitionKostkaMultiplicityInputR3 NilpotentJordanBasisInputR3
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2
open StaircaseInductionRestrictionR3 SourceLinearStaircaseIsotypicR3
open SelectorStabilizerGeometryR2 StandardLinearQuotientGenerationInputR3
open StandardLinearCharacterCoordinatesR3

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
    (hJordan : NilpotentJordanBasisInput.{0,0})
    (hGL : LinearCharacterFormulaInput h hb hJordan)
    (hres : LinearUnipotentRestrictionInput h hb hJordan)
    (K : Type) [Field K] [Finite K] (a : ℕ) (ha : 2 ≤ a)

/-- The canonical formula-labelled restriction on the standard SL group. -/
def character : Irr (Matrix.SpecialLinearGroup (Fin (dimension a)) K) :=
  GreenFormulaClosureCharactersR3.linearRestriction h hb hJordan hGL K (dimension a)
    (StaircaseDimensionR3.dimension_pos (by omega : 0 < a)) (partition a) hres

local notation "χ" => SourceLinearStaircaseCharacterR3.character h hb hJordan hGL hres
  K (AlgebraicClosure K) a ha
local notation "ψ" => character h hb hJordan hGL hres K a ha

theorem character_pullback (g : Ambient K (uniformLengths 1 a)) :
    χ g = ψ (specialEquiv K (uniformLengths 1 a) (dimension a) rfl g) :=
  pullbackCharacter_apply K (uniformLengths 1 a) (dimension a) rfl _ g

theorem character_field : (ψ).field = ⊥ :=
  GreenFormulaClosureCharactersR3.linearRestriction_field h hb hJordan hGL K (dimension a)
    (StaircaseDimensionR3.dimension_pos (by omega : 0 < a)) (partition a) hres

variable (ht : SchurTriangularityInput h) (hm : LinearMultiplicityInput h hb hJordan)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    [Group.IsPerfect (Ambient K (uniformLengths 1 a))]
    [IsSimpleGroup (Ambient K (uniformLengths 1 a) ⧸
      Subgroup.center (Ambient K (uniformLengths 1 a)))]
    (hKL : QuotientGenerationInput)

/-- The same constructed cover, with its original group identified with
standard SL and its action image the entire stabilizer of the canonical chi. -/
def realization
    (hΩ : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.cover a K χ))
    (hH : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.coverLower a K p χ)) :
    CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin (dimension a)) K)
    (ψ).realization (automorphisms ψ) :=
  SelectorRealizationCoordinatesR3.transport
    (specialEquiv K (uniformLengths 1 a) (dimension a) rfl) χ ψ
    (character_pullback h hb hJordan hGL hres K a ha)
    (SourceLinearUnipotentStaircaseR3.realization h hb hJordan hGL hres ht hm
      K (AlgebraicClosure K) p a ha hKL hΩ hH)

theorem realization_lower_field
    (hΩ : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.cover a K χ))
    (hH : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.coverLower a K p χ)) :
    (realization h hb hJordan hGL hres K a ha ht hm p hKL hΩ hH).pair.alpha.field =
      cyclotomicField p :=
  SourceLinearUnipotentStaircaseR3.realization_lower_field h hb hJordan hGL hres ht hm
    K (AlgebraicClosure K) p a ha hKL hΩ hH

theorem realization_action_range
    (hΩ : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.cover a K χ))
    (hH : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.coverLower a K p χ)) :
    (realization h hb hJordan hGL hres K a ha ht hm p hKL hΩ hH).action.range =
      automorphisms ψ :=
  (realization h hb hJordan hGL hres K a ha ht hm p hKL hΩ hH).action_range

include ht hm hKL in
/-- The exact original lower subgroup and beta retain their comparison with
the finite matched realization in standard coordinates. -/
theorem source_selector
    (hΩ : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.cover a K χ))
    (hH : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.coverLower a K p χ)) :
    lower K (uniformLengths 1 a) p < ⊤ ∧
    ∃ P : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin (dimension a)) K)
        (ψ).realization (automorphisms ψ),
      P.pair.alpha.field = cyclotomicField p ∧
      ∃ e : lower K (uniformLengths 1 a) p ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
        (∀ m, P.normalEquiv ⟨(e m).val, (e m).property.1⟩ =
          specialEquiv K (uniformLengths 1 a) (dimension a) rfl m.val) ∧
        (∀ m, P.pair.alpha.character (e m) = beta K (uniformLengths 1 a) p χ
          (SourceLinearUnipotentStaircaseR3.original_multiplicity h hb hJordan hGL hres ht hm
            K (AlgebraicClosure K) p a ha) m) := by
  obtain ⟨hproper, _, _, P, hfield, e, hnormal, hbeta⟩ :=
    SourceLinearUnipotentStaircaseR3.source_selector h hb hJordan hGL hres ht hm
      K (AlgebraicClosure K) p a ha hKL hΩ hH
  let Q := SelectorRealizationCoordinatesR3.transport
    (specialEquiv K (uniformLengths 1 a) (dimension a) rfl) χ ψ
    (character_pullback h hb hJordan hGL hres K a ha) P
  refine ⟨hproper, Q, hfield, e, ?_, hbeta⟩
  intro m
  exact congrArg (specialEquiv K (uniformLengths 1 a) (dimension a) rfl) (hnormal m)

end Feit.SourceLinearStaircaseStandardR3
