import Feit.SourceUnitaryUnipotentStaircaseR3
import Feit.GreenFormulaClosureCharactersR3

/-! The actual standard-SU source conclusion with the coefficient algebraic
closure and quadratic embedding constructed internally. The stronger original
M/beta identification remains in SourceUnitaryUnipotentStaircaseR3; this is its
literal chosen-ambient-field specialization, with the same realization. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryStaircaseStandardR3
open HallLittlewoodIntegralBasisInputR3 HallLittlewoodSchurTriangularityR3
open NilpotentJordanBasisInputR3 GreenCharacterFormulaInputR3
open GreenUnipotentRestrictionInputR3 CenteredUnipotentCharacterValuesR2
open StaircaseInductionRestrictionR3 StandardUnitaryStaircaseIsotypicR3

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})
  (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hres : UnitaryUnipotentRestrictionInput h hb hJordan)
  (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (a : ℕ) (ha : 2 ≤ a)

abbrev character := SourceUnitaryUnipotentStaircaseR3.character h hb hJordan hGU hres
  F K (AlgebraicClosure F) hquad (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) a ha

local notation "χ" => character h hb hJordan hGU hres F K hquad a ha

theorem character_field : (χ).field = ⊥ :=
  SourceUnitaryUnipotentStaircaseR3.character_field h hb hJordan hGU hres F K
    (AlgebraicClosure F) hquad (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad) a ha

variable (ht : SchurTriangularityInput h)
  (hm : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  [Group.IsPerfect (Ambient F K hquad (uniformLengths 1 a))]
  [IsSimpleGroup (Ambient F K hquad (uniformLengths 1 a) ⧸
    Subgroup.center (Ambient F K hquad (uniformLengths 1 a)))]
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)

include ht hm hKL in
/-- Source Proposition6.3, unitary sign, on the genuine standard SU of the
proved triangular dimension. No auxiliary closure/embedding, chosen character,
rationality, multiplicity-one or matched-pair conclusion is assumed. -/
theorem source_selector
    (hOmega : BrauerRealisationInput (SourceUnitaryStaircaseSelectorR3.cover a F K hquad χ))
    (hLower : BrauerRealisationInput (SourceUnitaryStaircaseSelectorR3.coverLower a F K hquad p χ)) :
    lower F K hquad (uniformLengths 1 a) p < ⊤ ∧
    ∃ P : CyclotomicMatchedPairRealization (Ambient F K hquad (uniformLengths 1 a))
        (χ).realization (SelectorStabilizerGeometryR2.automorphisms χ),
      P.pair.alpha.field = cyclotomicField p ∧
      ∃ iso : lower F K hquad (uniformLengths 1 a) p ≃*
          (P.normal ⊓ P.lower : Subgroup P.ambient),
        ∀ m, P.normalEquiv ⟨(iso m).val, (iso m).property.1⟩ = m.val := by
  obtain ⟨hproper, _, _, P, hfield, iso, hnormal, _⟩ :=
    SourceUnitaryUnipotentStaircaseR3.source_selector h hb hJordan hGU hres F K
      (AlgebraicClosure F) hquad (FiniteFieldFrobeniusCayleyR2.closureEmbedding F K hquad)
      a ha ht hm p hKL hOmega hLower
  exact ⟨hproper, P, hfield, iso, hnormal⟩

end Feit.SourceUnitaryStaircaseStandardR3
