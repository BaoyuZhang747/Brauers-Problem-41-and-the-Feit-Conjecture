import Feit.StandardUnitaryStaircaseIsotypicR3
import Feit.SourceUnitaryFullSupplementR3
import Feit.SourceSelectorMatchedPairR2

/-! CONDITIONAL AUXILIARY for the literal unitary unipotent staircase.
The ambient group is identity-Gram SU and its U1 is the image of the original
signed-matrix U1 under the proved Hermitian standardization. Its eta retains
the exact original values. The lower subgroup is the actual normalizer-character
stabilizer and beta is its actual isotypic trace.

The original chi's rationality and actual eta-restriction multiplicity one
remain OPEN character-identification obligations. They are not literature
inputs and this file does not complete the manuscript proposition. The reviewed
universal KL input and the two established Brauer realization inputs on the
actual constructed finite groups remain explicit. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUnitaryStaircaseSelectorR3
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2
open StandardUnitaryStaircaseIsotypicR3 SelectorStabilizerGeometryR2
open StandardUnitaryQuotientGenerationInputR3

variable (a : ℕ) (ha : 2 ≤ a)
    (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    [Group.IsPerfect (Ambient F K hquad (uniformLengths 1 a))]
    [IsSimpleGroup (Ambient F K hquad (uniformLengths 1 a) ⧸
      Subgroup.center (Ambient F K hquad (uniformLengths 1 a)))]

local instance ambient_finite : Finite (Ambient F K hquad (uniformLengths 1 a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include ha in
theorem support : ∃ i, 2 ≤ uniformLengths 1 a i := by
  refine ⟨⟨0, by omega⟩, ?_⟩
  simpa [uniformLengths] using ha

variable (χ : Irr (Ambient F K hquad (uniformLengths 1 a)))

local instance : Nonempty (Fin χ.realization.dimension) := ⟨⟨0, χ.realization.degree_pos⟩⟩

abbrev originalRepresentation := χ.realization.representation

local instance originalRepresentation_irreducible :
    Representation.IsIrreducible (originalRepresentation a F K hquad χ) :=
  χ.realization.irreducible

omit [Group.IsPerfect (Ambient F K hquad (uniformLengths 1 a))]
    [IsSimpleGroup (Ambient F K hquad (uniformLengths 1 a) ⧸
      Subgroup.center (Ambient F K hquad (uniformLengths 1 a)))] in
theorem originalRepresentation_character (n : Ambient F K hquad (uniformLengths 1 a)) :
    (originalRepresentation a F K hquad χ).character n = χ n :=
  congrFun χ.realization_character n

abbrev cover := SourceSelectorCoverR2.Cover χ (originalRepresentation a F K hquad χ)
  (originalRepresentation_character a F K hquad χ)

abbrev coverLower := SourceSelectorCoverR2.lower χ (originalRepresentation a F K hquad χ)
  (originalRepresentation_character a F K hquad χ) (upper F K hquad (uniformLengths 1 a))
  (eta F K hquad (uniformLengths 1 a) p)

variable (hKL : QuotientGenerationInput)
    (hmult : characterInnerProduct (eta F K hquad (uniformLengths 1 a) p :
      upper F K hquad (uniformLengths 1 a) → ℂ)
      ((χ : Ambient F K hquad (uniformLengths 1 a) → ℂ) ∘
        (upper F K hquad (uniformLengths 1 a)).subtype) = 1)
    (hrational : χ.field = ⊥)
    (hΩ : BrauerRealisationInput (cover a F K hquad χ))
    (hH : BrauerRealisationInput (coverLower a F K hquad p χ))

/-- The actual selector on the original standard-SU chi and the same U1/eta. -/
def realization : CyclotomicMatchedPairRealization (Ambient F K hquad (uniformLengths 1 a))
    χ.realization (automorphisms χ) :=
  SourceSelectorCoverR2.selectorRealization χ (originalRepresentation a F K hquad χ)
    (originalRepresentation_character a F K hquad χ) (upper F K hquad (uniformLengths 1 a))
    (eta F K hquad (uniformLengths 1 a) p)
    (realization_multiplicity F K hquad (uniformLengths 1 a) p χ hmult)
    (SourceUnitaryFullSupplementR3.character_innerProduct a ha F K hquad p hKL χ)
    (lower_lt_top F K hquad (uniformLengths 1 a) p (support a ha))
    (by rw [hrational]; exact bot_le) hΩ hH

theorem realization_lower_field :
    (realization a ha F K hquad p χ hKL hmult hrational hΩ hH).pair.alpha.field =
      cyclotomicField p := by
  change (SourceSelectorCoverR2.intersectionCharacter χ (originalRepresentation a F K hquad χ)
    (originalRepresentation_character a F K hquad χ) (upper F K hquad (uniformLengths 1 a))
    (eta F K hquad (uniformLengths 1 a) p)
    (realization_multiplicity F K hquad (uniformLengths 1 a) p χ hmult)).field = _
  rw [SourceSelectorCoverR2.intersectionCharacter_field]
  exact beta_field F K hquad (uniformLengths 1 a) p χ hmult (support a ha) hrational

include ha hKL hrational hΩ hH in
/-- Conditional source conclusion retaining original M, beta, chi, and the
entire actual chi-stabilizing automorphism image. hmult and hrational remain
visible unresolved source-character obligations. -/
theorem conditional_source_selector :
    lower F K hquad (uniformLengths 1 a) p < ⊤ ∧
    Representation.IsIrreducible (betaRepresentation F K hquad (uniformLengths 1 a) p χ) ∧
    (beta F K hquad (uniformLengths 1 a) p χ hmult).field = cyclotomicField p ∧
    ∃ P : CyclotomicMatchedPairRealization (Ambient F K hquad (uniformLengths 1 a))
        χ.realization (automorphisms χ),
      P.pair.alpha.field = cyclotomicField p ∧
      ∃ e : lower F K hquad (uniformLengths 1 a) p ≃*
          (P.normal ⊓ P.lower : Subgroup P.ambient),
        (∀ m, P.normalEquiv ⟨(e m).val, (e m).property.1⟩ = m.val) ∧
        (∀ m, P.pair.alpha.character (e m) = beta F K hquad (uniformLengths 1 a) p χ hmult m) := by
  refine ⟨lower_lt_top F K hquad (uniformLengths 1 a) p (support a ha),
    betaRepresentation_irreducible F K hquad (uniformLengths 1 a) p χ hmult,
    beta_field F K hquad (uniformLengths 1 a) p χ hmult (support a ha) hrational,
    realization a ha F K hquad p χ hKL hmult hrational hΩ hH,
    realization_lower_field a ha F K hquad p χ hKL hmult hrational hΩ hH,
    SourceSelectorCoverR2.intersectionEquiv χ (originalRepresentation a F K hquad χ)
      (originalRepresentation_character a F K hquad χ) (upper F K hquad (uniformLengths 1 a))
      (eta F K hquad (uniformLengths 1 a) p), ?_, ?_⟩
  · intro m
    change (SourceSelectorCoverR2.normalEquiv χ (originalRepresentation a F K hquad χ)
      (originalRepresentation_character a F K hquad χ)).symm
        (SourceSelectorCoverR2.normalEquiv χ (originalRepresentation a F K hquad χ)
          (originalRepresentation_character a F K hquad χ) m.val) = m.val
    exact MulEquiv.symm_apply_apply _ _
  · intro m
    change (SourceSelectorCoverR2.intersectionCharacter χ (originalRepresentation a F K hquad χ)
      (originalRepresentation_character a F K hquad χ) (upper F K hquad (uniformLengths 1 a))
      (eta F K hquad (uniformLengths 1 a) p)
      (realization_multiplicity F K hquad (uniformLengths 1 a) p χ hmult)).character
        (SourceSelectorCoverR2.intersectionEquiv χ (originalRepresentation a F K hquad χ)
          (originalRepresentation_character a F K hquad χ) (upper F K hquad (uniformLengths 1 a))
          (eta F K hquad (uniformLengths 1 a) p) m) = _
    rw [SourceSelectorCoverR2.intersectionCharacter_apply, MulEquiv.symm_apply_apply]
    rfl

end Feit.SourceUnitaryStaircaseSelectorR3
