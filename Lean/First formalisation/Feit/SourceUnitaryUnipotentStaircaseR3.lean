import Feit.SourceStaircaseMultiplicityR3
import Feit.GreenFormulaRestrictionsR3
import Feit.StaircaseDimensionR3
import Feit.SourceUnitaryStaircaseSelectorR3

/-! The original usual staircase character is the actual
irreducible restriction of the concrete formula-valued GU character.
Rationality and original eta multiplicity one are proved, not supplied as
application premises. Every universal published background input remains
explicit. The exact source classification of the formula label is recorded
separately from kernel checking. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryUnipotentStaircaseR3
open HallLittlewoodIntegralBasisInputR3 HallLittlewoodSchurTriangularityR3
open NilpotentJordanBasisInputR3 GreenCharacterFormulaInputR3
open GreenUnipotentRestrictionInputR3 GreenFormulaCharactersR3 GreenFormulaRestrictionsR3
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2
open StaircaseInductionRestrictionR3 StandardUnitaryStaircaseIsotypicR3

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})
  (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hres : UnitaryUnipotentRestrictionInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (a : ℕ) (ha : 2 ≤ a)

abbrev ambientCharacter := unitaryCharacter h hb hJordan hGU F K L hquad e
  (dimension a) (StaircaseDimensionR3.dimension_pos (by omega)) (partition a)

abbrev character := unitaryRestriction h hb hJordan hGU hres F K L hquad e
  (dimension a) (StaircaseDimensionR3.dimension_pos (by omega)) (partition a)

local notation "χ" => character h hb hJordan hGU hres F K L hquad e a ha
local notation "ρ" => ambientCharacter h hb hJordan hGU F K L hquad e a ha

theorem character_restriction (g : Ambient F K hquad (uniformLengths 1 a)) :
    χ g = ρ (CenteredStandardSpecialUnitaryR3.toGU F K hquad _ g) :=
  unitaryRestriction_apply h hb hJordan hGU hres F K L hquad e _ _ (partition a) g

theorem character_field : (χ).field = ⊥ :=
  unitaryRestriction_field h hb hJordan hGU hres F K L hquad e _ _ (partition a)

theorem character_value (g : Ambient F K hquad (uniformLengths 1 a)) :
    χ g = (FiniteGreenMatrixValuesR3.unitaryValue h hb F K L hquad e hJordan
      (dimension a) (partition a) (CenteredStandardSpecialUnitaryR3.toGU F K hquad _ g) : ℂ) :=
  unitaryRestriction_value h hb hJordan hGU hres F K L hquad e _ _ (partition a) g

theorem character_unique (chi : Irr (Ambient F K hquad (uniformLengths 1 a)))
    (hchi : ∀ g, chi g = (FiniteGreenMatrixValuesR3.unitaryValue h hb F K L hquad e hJordan
      (dimension a) (partition a) (CenteredStandardSpecialUnitaryR3.toGU F K hquad _ g) : ℂ)) :
    chi = χ :=
  Irr.ext (fun g => (hchi g).trans
    (character_value h hb hJordan hGU hres F K L hquad e a ha g).symm)

variable (ht : SchurTriangularityInput h)
  (hm : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

local instance : Finite (Ambient F K hquad (uniformLengths 1 a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include ht hm in
theorem multiplicity_one :
    characterInnerProduct (eta F K hquad (uniformLengths 1 a) p)
      ((χ : Ambient F K hquad (uniformLengths 1 a) → ℂ) ∘
        (upper F K hquad (uniformLengths 1 a)).subtype) = 1 :=
  SourceStaircaseMultiplicityR3.unitary_original_multiplicity h hb hJordan ht hm
    F K L hquad e p a (StaircaseDimensionR3.dimension_pos (by omega)) ρ
    (unitaryCharacter_apply h hb hJordan hGU F K L hquad e _ _ (partition a)) χ
    (character_restriction h hb hJordan hGU hres F K L hquad e a ha)

variable [Group.IsPerfect (Ambient F K hquad (uniformLengths 1 a))]
  [IsSimpleGroup (Ambient F K hquad (uniformLengths 1 a) ⧸
    Subgroup.center (Ambient F K hquad (uniformLengths 1 a)))]
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)

include hKL in
theorem source_selector
    (hOmega : BrauerRealisationInput (SourceUnitaryStaircaseSelectorR3.cover a F K hquad χ))
    (hLower : BrauerRealisationInput (SourceUnitaryStaircaseSelectorR3.coverLower a F K hquad p χ)) :
    lower F K hquad (uniformLengths 1 a) p < ⊤ ∧
    Representation.IsIrreducible (betaRepresentation F K hquad (uniformLengths 1 a) p χ) ∧
    (beta F K hquad (uniformLengths 1 a) p χ
      (multiplicity_one h hb hJordan hGU hres F K L hquad e a ha ht hm p)).field = cyclotomicField p ∧
    ∃ P : CyclotomicMatchedPairRealization (Ambient F K hquad (uniformLengths 1 a))
        (χ).realization (SelectorStabilizerGeometryR2.automorphisms χ),
      P.pair.alpha.field = cyclotomicField p ∧
      ∃ iso : lower F K hquad (uniformLengths 1 a) p ≃*
          (P.normal ⊓ P.lower : Subgroup P.ambient),
        (∀ m, P.normalEquiv ⟨(iso m).val, (iso m).property.1⟩ = m.val) ∧
        (∀ m, P.pair.alpha.character (iso m) = beta F K hquad (uniformLengths 1 a) p χ
          (multiplicity_one h hb hJordan hGU hres F K L hquad e a ha ht hm p) m) :=
  SourceUnitaryStaircaseSelectorR3.conditional_source_selector a ha F K hquad p χ hKL
    (multiplicity_one h hb hJordan hGU hres F K L hquad e a ha ht hm p)
    (character_field h hb hJordan hGU hres F K L hquad e a ha) hOmega hLower

end Feit.SourceUnitaryUnipotentStaircaseR3
