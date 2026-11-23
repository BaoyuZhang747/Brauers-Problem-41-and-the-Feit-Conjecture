import Feit.SourceStaircaseClassicalStructureR6
import Feit.SourceLinearUnipotentStaircaseR3
import Feit.SourceUnitaryUnipotentStaircaseR3

/-! Actual original unipotent staircase selectors with classical structure
derived from the registered universal inputs and source dimension bounds.
The original lower subgroup and actual selected beta, their exact field,
and the full automorphism-stabilizer cover/trace are unchanged. Rationality
and original eta multiplicity remain proved by the existing formula theorems.
No perfectness, simple quotient, field or multiplicity is newly assumed.
The unitary dimension-three exception remains an explicit numerical guard. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnipotentStaircaseConclusionsR6
open HallLittlewoodIntegralBasisInputR3 HallLittlewoodSchurTriangularityR3
open GreenCharacterFormulaInputR3 GreenUnipotentRestrictionInputR3
open AllPartitionKostkaMultiplicityInputR3 NilpotentJordanBasisInputR3
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2
open StaircaseInductionRestrictionR3 SelectorStabilizerGeometryR2

section Linear
open SourceLinearStaircaseIsotypicR3 SourceLinearUnipotentStaircaseR3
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

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)

include hKL hClassical in
theorem linear_source_selector :
    letI : Group.IsPerfect (Ambient K (uniformLengths 1 a)) :=
      (SourceStaircaseClassicalStructureR6.linear_structure K a hClassical ha).1
    letI : IsSimpleGroup (Ambient K (uniformLengths 1 a) ⧸
      Subgroup.center (Ambient K (uniformLengths 1 a))) :=
      (SourceStaircaseClassicalStructureR6.linear_structure K a hClassical ha).2
    ∀ (hΩ : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.cover a K χ))
      (hH : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.coverLower a K p χ)),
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
          (original_multiplicity h hb hJordan hGL hres ht hm K L p a ha) m) := by
  have hgroup := SourceStaircaseClassicalStructureR6.linear_structure K a hClassical ha
  letI : Group.IsPerfect (Ambient K (uniformLengths 1 a)) := hgroup.1
  letI : IsSimpleGroup (Ambient K (uniformLengths 1 a) ⧸
    Subgroup.center (Ambient K (uniformLengths 1 a))) := hgroup.2
  intro hΩ hH
  exact SourceLinearUnipotentStaircaseR3.source_selector
    h hb hJordan hGL hres ht hm K L p a ha hKL hΩ hH

end Linear

section Unitary
open StandardUnitaryStaircaseIsotypicR3 SourceUnitaryUnipotentStaircaseR3
variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})
  (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hres : UnitaryUnipotentRestrictionInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (a : ℕ) (ha : 2 ≤ a)

local notation "χ" => SourceUnitaryUnipotentStaircaseR3.character
  h hb hJordan hGU hres F K L hquad e a ha

variable (ht : SchurTriangularityInput h)
  (hm : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

local instance : Finite (Ambient F K hquad (uniformLengths 1 a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)
  (hq : dimension a=3 → 2<Nat.card F)

include hKL hClassical hq in
theorem unitary_source_selector :
    letI : Group.IsPerfect (Ambient F K hquad (uniformLengths 1 a)) :=
      (SourceStaircaseClassicalStructureR6.unitary_structure F K hquad a hClassical ha hq).1
    letI : IsSimpleGroup (Ambient F K hquad (uniformLengths 1 a) ⧸
      Subgroup.center (Ambient F K hquad (uniformLengths 1 a))) :=
      (SourceStaircaseClassicalStructureR6.unitary_structure F K hquad a hClassical ha hq).2
    ∀ (hOmega : BrauerRealisationInput (SourceUnitaryStaircaseSelectorR3.cover a F K hquad χ))
      (hLower : BrauerRealisationInput (SourceUnitaryStaircaseSelectorR3.coverLower a F K hquad p χ)),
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
          (multiplicity_one h hb hJordan hGU hres F K L hquad e a ha ht hm p) m) := by
  have hgroup := SourceStaircaseClassicalStructureR6.unitary_structure F K hquad a hClassical ha hq
  letI : Group.IsPerfect (Ambient F K hquad (uniformLengths 1 a)) := hgroup.1
  letI : IsSimpleGroup (Ambient F K hquad (uniformLengths 1 a) ⧸
    Subgroup.center (Ambient F K hquad (uniformLengths 1 a))) := hgroup.2
  intro hOmega hLower
  exact SourceUnitaryUnipotentStaircaseR3.source_selector
    h hb hJordan hGU hres F K L hquad e a ha ht hm p hKL hOmega hLower

end Unitary
end Feit.SourceUnipotentStaircaseConclusionsR6
