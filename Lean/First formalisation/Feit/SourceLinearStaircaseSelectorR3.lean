import Feit.SourceLinearStaircaseIsotypicR3
import Feit.SourceLinearFullSupplementR3
import Feit.SourceSelectorMatchedPairR2

/-! CONDITIONAL AUXILIARY for the linear unipotent staircase. The group,
U1, eta, original character chi, isotypic subspace and automorphism image
are literal. The original chi's rationality and actual restriction
multiplicity one are explicit OPEN character-identification obligations;
they are not literature inputs and this file does not complete the
manuscript proposition. The reviewed universal KL input and general Brauer
realization inputs for the actual constructed finite groups remain visible.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearStaircaseSelectorR3
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2
open SourceLinearStaircaseIsotypicR3 SelectorStabilizerGeometryR2
open StandardLinearQuotientGenerationInputR3

variable (a : ℕ) (ha : 2 ≤ a) (K : Type) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    [Group.IsPerfect (Ambient K (uniformLengths 1 a))]
    [IsSimpleGroup (Ambient K (uniformLengths 1 a) ⧸
      Subgroup.center (Ambient K (uniformLengths 1 a)))]

include ha in
theorem support : ∃ i, 2 ≤ uniformLengths 1 a i := by
  refine ⟨⟨0, by omega⟩, ?_⟩
  simpa [uniformLengths] using ha

variable (χ : Irr (Ambient K (uniformLengths 1 a)))

local instance : Nonempty (Fin χ.realization.dimension) := ⟨⟨0, χ.realization.degree_pos⟩⟩

abbrev originalRepresentation := χ.realization.representation

local instance : Representation.IsIrreducible (originalRepresentation a K χ) :=
  χ.realization.irreducible

omit [Finite K] [Group.IsPerfect (Ambient K (uniformLengths 1 a))]
    [IsSimpleGroup (Ambient K (uniformLengths 1 a) ⧸
      Subgroup.center (Ambient K (uniformLengths 1 a)))] in
theorem originalRepresentation_character (n : Ambient K (uniformLengths 1 a)) :
    (originalRepresentation a K χ).character n = χ n :=
  congrFun χ.realization_character n

abbrev cover := SourceSelectorCoverR2.Cover χ (originalRepresentation a K χ)
  (originalRepresentation_character a K χ)

abbrev coverLower := SourceSelectorCoverR2.lower χ (originalRepresentation a K χ)
  (originalRepresentation_character a K χ) (upper K (uniformLengths 1 a))
  (eta K (uniformLengths 1 a) p)

variable (hKL : QuotientGenerationInput)
    (hmult : characterInnerProduct (eta K (uniformLengths 1 a) p :
      upper K (uniformLengths 1 a) → ℂ)
      ((χ : Ambient K (uniformLengths 1 a) → ℂ) ∘
        (upper K (uniformLengths 1 a)).subtype) = 1)
    (hrational : χ.field = ⊥)
    (hΩ : BrauerRealisationInput (cover a K χ))
    (hH : BrauerRealisationInput (coverLower a K p χ))

/-- The actual selector on the original chi; neither model nor return data
is supplied as a desired conclusion. -/
def realization : CyclotomicMatchedPairRealization (Ambient K (uniformLengths 1 a))
    χ.realization (automorphisms χ) :=
  SourceSelectorCoverR2.selectorRealization χ (originalRepresentation a K χ)
    (originalRepresentation_character a K χ) (upper K (uniformLengths 1 a))
    (eta K (uniformLengths 1 a) p)
    (realization_multiplicity K (uniformLengths 1 a) p χ hmult)
    (SourceLinearFullSupplementR3.character_innerProduct hKL a ha K p χ)
    (lower_lt_top K (uniformLengths 1 a) p (support a ha))
    (by rw [hrational]; exact bot_le) hΩ hH

theorem realization_lower_field :
    (realization a ha K p χ hKL hmult hrational hΩ hH).pair.alpha.field =
      cyclotomicField p := by
  change (SourceSelectorCoverR2.intersectionCharacter χ (originalRepresentation a K χ)
    (originalRepresentation_character a K χ) (upper K (uniformLengths 1 a))
    (eta K (uniformLengths 1 a) p)
    (realization_multiplicity K (uniformLengths 1 a) p χ hmult)).field = _
  rw [SourceSelectorCoverR2.intersectionCharacter_field]
  exact beta_field K (uniformLengths 1 a) p χ hmult (support a ha) hrational

include ha hKL hrational hΩ hH in
/-- Conditional source conclusion with the same original subgroup M, beta,
chi, and full prescribed character-stabilizing automorphism image. The
unproved application premises hmult and hrational are visible in the type. -/
theorem conditional_source_selector :
    lower K (uniformLengths 1 a) p < ⊤ ∧
    Representation.IsIrreducible (betaRepresentation K (uniformLengths 1 a) p χ) ∧
    (beta K (uniformLengths 1 a) p χ hmult).field = cyclotomicField p ∧
    ∃ P : CyclotomicMatchedPairRealization (Ambient K (uniformLengths 1 a))
        χ.realization (automorphisms χ),
      P.pair.alpha.field = cyclotomicField p ∧
      ∃ e : lower K (uniformLengths 1 a) p ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
        (∀ m, P.normalEquiv ⟨(e m).val, (e m).property.1⟩ = m.val) ∧
        (∀ m, P.pair.alpha.character (e m) = beta K (uniformLengths 1 a) p χ hmult m) := by
  refine ⟨lower_lt_top K (uniformLengths 1 a) p (support a ha),
    betaRepresentation_irreducible K (uniformLengths 1 a) p χ hmult,
    beta_field K (uniformLengths 1 a) p χ hmult (support a ha) hrational,
    realization a ha K p χ hKL hmult hrational hΩ hH,
    realization_lower_field a ha K p χ hKL hmult hrational hΩ hH,
    SourceSelectorCoverR2.intersectionEquiv χ (originalRepresentation a K χ)
      (originalRepresentation_character a K χ) (upper K (uniformLengths 1 a))
      (eta K (uniformLengths 1 a) p), ?_, ?_⟩
  · intro m
    change (SourceSelectorCoverR2.normalEquiv χ (originalRepresentation a K χ)
      (originalRepresentation_character a K χ)).symm
        (SourceSelectorCoverR2.normalEquiv χ (originalRepresentation a K χ)
          (originalRepresentation_character a K χ) m.val) = m.val
    exact MulEquiv.symm_apply_apply _ _
  · intro m
    change (SourceSelectorCoverR2.intersectionCharacter χ (originalRepresentation a K χ)
      (originalRepresentation_character a K χ) (upper K (uniformLengths 1 a))
      (eta K (uniformLengths 1 a) p)
      (realization_multiplicity K (uniformLengths 1 a) p χ hmult)).character
        (SourceSelectorCoverR2.intersectionEquiv χ (originalRepresentation a K χ)
          (originalRepresentation_character a K χ) (upper K (uniformLengths 1 a))
          (eta K (uniformLengths 1 a) p) m) = _
    rw [SourceSelectorCoverR2.intersectionCharacter_apply, MulEquiv.symm_apply_apply]
    rfl

end Feit.SourceLinearStaircaseSelectorR3
