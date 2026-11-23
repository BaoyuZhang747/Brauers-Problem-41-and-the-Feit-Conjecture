import Feit.SourceSingletonStaircaseCoordinatesR6
import Feit.SelectorRealizationCoordinatesR3

/-! The same original staircase lower subgroup, beta and matched cover,
transported to every original singleton constituent. The existing matched
realization transport is reused; all character comparisons come from the
proved singleton constituent identity. There is no selected-character or
geometric-rho comparison premise, and the source cover inputs are unchanged. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceSingletonSelectorTransportR6
open SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6

private theorem transport_same {A B : Type} [Group A] [Group B]
    (e : A ≃* B) (theta : Irr A) (chi : Irr B) (hchar : ∀x,theta x=chi (e x))
    (M : Subgroup A) (beta : Irr M) (hproper : M<⊤)
    (P : CyclotomicMatchedPairRealization A theta.realization (automorphisms theta))
    (E : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient))
    (hE : ∀m,P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val)
    (htrace : ∀m,P.pair.alpha.character (E m)=beta m) :
    upper e M<⊤ ∧ (eta e M beta).field=beta.field ∧
      ∃Q : CyclotomicMatchedPairRealization B chi.realization (automorphisms chi),
        Q.pair.alpha.field=P.pair.alpha.field ∧
        ∃E0 : upper e M ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient),
          (∀m,Q.normalEquiv ⟨(E0 m).val,(E0 m).property.1⟩=m.val) ∧
          (∀m,Q.pair.alpha.character (E0 m)=eta e M beta m) := by
  have hproper' : upper e M<⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    apply ne_of_lt hproper
    apply Subgroup.map_injective (f:=e.toMonoidHom) e.injective
    change upper e M=Subgroup.map e.toMonoidHom ⊤
    rw [he,Subgroup.map_top_of_surjective _ e.surjective]
  let Q := SelectorRealizationCoordinatesR3.transport e theta chi hchar P
  refine ⟨hproper',eta_field e M beta,Q,rfl,(upperEquiv e M).symm.trans E,?_,?_⟩
  · intro m
    change e (P.normalEquiv ⟨(E ((upperEquiv e M).symm m)).val,
      (E ((upperEquiv e M).symm m)).property.1⟩)=m.val
    rw [hE]
    exact congrArg Subtype.val ((upperEquiv e M).apply_symm_apply m)
  · intro m
    change P.pair.alpha.character (E ((upperEquiv e M).symm m))=eta e M beta m
    rw [htrace]
    exact (VirtualFiberProduct.pullbackIrr_apply (upperEquiv e M).symm beta m).symm

open HallLittlewoodIntegralBasisInputR3 HallLittlewoodSchurTriangularityR3
open NilpotentJordanBasisInputR3 CenteredUnipotentCharacterValuesR2
open OrdinaryUniformTorusLabelR6 ActualSourceScalarLabelsR5 OrdinaryUniformRootCosetR6
open SourceSingletonStaircaseCoordinatesR6 StaircaseInductionRestrictionR3

section Linear
variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hUnip : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hres : GreenUnipotentRestrictionInputR3.LinearUnipotentRestrictionInput h hb hJordan)
  (ht : SchurTriangularityInput h)
  (hm : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (lam : Lˣ)
  (a : ℕ) (ha : 2≤a)
  (hstable : Stable (FiniteMatrixPrimaryOrbitsR3.scalarFrobenius F L) 1 lam)
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)
local notation "theta" => SourceLinearStaircaseCharacterR3.character h hb hJordan hUnip hres F L a ha
local notation "M" => SourceLinearStaircaseIsotypicR3.lower F (uniformLengths 1 a) p
local notation "beta" => SourceLinearStaircaseIsotypicR3.beta F (uniformLengths 1 a) p theta
  (SourceLinearUnipotentStaircaseR3.original_multiplicity h hb hJordan hUnip hres ht hm F L p a ha)
local notation "rho" => FullGreenFormulaCharactersR4.linearCharacter h hb hJordan hGL F L (rank 1 a)
  (rank_pos (by omega)) (OrdinaryUniformActualLabelsR6.linearDualLabel F L p psi 1 (by simp) lam a (by omega) hstable)

local instance : Nonempty (Fin (theta).realization.dimension) :=
  ⟨⟨0, (theta).realization.degree_pos⟩⟩
local instance : Representation.IsIrreducible (theta).realization.representation :=
  (theta).realization.irreducible

include hKL hClassical in
theorem linear_source_selector :
    letI : Group.IsPerfect (SourceLinearStaircaseIsotypicR3.Ambient F (uniformLengths 1 a)) :=
      (SourceStaircaseClassicalStructureR6.linear_structure F a hClassical ha).1
    letI : IsSimpleGroup (SourceLinearStaircaseIsotypicR3.Ambient F (uniformLengths 1 a) ⧸
      Subgroup.center (SourceLinearStaircaseIsotypicR3.Ambient F (uniformLengths 1 a))) :=
      (SourceStaircaseClassicalStructureR6.linear_structure F a hClassical ha).2
    ∀(hOmega : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.cover a F theta))
      (hLower : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.coverLower a F p theta))
      (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank 1 a)) F)),
    Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho →
    upper (linearEquiv F a) M<⊤ ∧ (eta (linearEquiv F a) M beta).field=cyclotomicField p ∧
    ∃P : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin (rank 1 a)) F)
        chi.realization (automorphisms chi),
      P.pair.alpha.field=cyclotomicField p ∧
      ∃E : upper (linearEquiv F a) M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
        (∀m,P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
        (∀m,P.pair.alpha.character (E m)=eta (linearEquiv F a) M beta m) := by
  letI := (SourceStaircaseClassicalStructureR6.linear_structure F a hClassical ha).1
  letI := (SourceStaircaseClassicalStructureR6.linear_structure F a hClassical ha).2
  intro hOmega hLower chi hchi
  obtain ⟨hM,_,hbeta,P,hP,E,hE,htrace⟩ :=
    SourceUnipotentStaircaseConclusionsR6.linear_source_selector h hb hJordan hUnip hres ht hm
      F L p a ha hKL hClassical hOmega hLower
  obtain ⟨hM',hb',Q,hQ,E0,hE0,htrace0⟩ := transport_same (linearEquiv F a) theta chi
    (linear_constituent_value h hb hJordan hUnip hres F L a ha hGL p psi lam hstable chi hchi)
    M beta hM P E hE htrace
  exact ⟨hM',hb'.trans hbeta,Q,hQ.trans hP,E0,hE0,htrace0⟩
end Linear

section Unitary
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hUnip : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hres : GreenUnipotentRestrictionInputR3.UnitaryUnipotentRestrictionInput h hb hJordan)
  (ht : SchurTriangularityInput h)
  (hm : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [IsAlgClosed L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (lam : Lˣ)
  (a : ℕ) (ha : 2≤a)
  (hstable : Stable (FiniteUnitaryEigenKernelProfilesR3.inverseFrobenius F L) 1 lam)
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)
  (hq : dimension a=3 → 2<Nat.card F)
local notation "theta" => SourceUnitaryUnipotentStaircaseR3.character h hb hJordan hUnip hres F K L hquad e a ha
local notation "M" => StandardUnitaryStaircaseIsotypicR3.lower F K hquad (uniformLengths 1 a) p
local notation "beta" => StandardUnitaryStaircaseIsotypicR3.beta F K hquad (uniformLengths 1 a) p theta
  (SourceUnitaryUnipotentStaircaseR3.multiplicity_one h hb hJordan hUnip hres F K L hquad e a ha ht hm p)
local notation "rho" => FullGreenFormulaCharactersR4.unitaryCharacter h hb hJordan hGU F K L hquad e (rank 1 a)
  (rank_pos (by omega)) (OrdinaryUniformActualLabelsR6.unitaryDualLabel F L p psi 1 (by simp) lam a (by omega) hstable)
local instance finiteSpecial (r : ℕ) : Finite (standardSU F K hquad r) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

include hKL hClassical hq in
theorem unitary_source_selector :
    letI : Group.IsPerfect (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths 1 a)) :=
      (SourceStaircaseClassicalStructureR6.unitary_structure F K hquad a hClassical ha hq).1
    letI : IsSimpleGroup (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths 1 a) ⧸
      Subgroup.center (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths 1 a))) :=
      (SourceStaircaseClassicalStructureR6.unitary_structure F K hquad a hClassical ha hq).2
    ∀(hOmega : BrauerRealisationInput (SourceUnitaryStaircaseSelectorR3.cover a F K hquad theta))
      (hLower : BrauerRealisationInput (SourceUnitaryStaircaseSelectorR3.coverLower a F K hquad p theta))
      (chi : Irr (standardSU F K hquad (rank 1 a))),
    Irr.LiesAbove (toGU F K hquad (rank 1 a)) chi rho →
    upper (unitaryEquiv F K hquad a) M<⊤ ∧
      (eta (unitaryEquiv F K hquad a) M beta).field=cyclotomicField p ∧
    ∃P : CyclotomicMatchedPairRealization (standardSU F K hquad (rank 1 a))
        chi.realization (automorphisms chi),
      P.pair.alpha.field=cyclotomicField p ∧
      ∃E : upper (unitaryEquiv F K hquad a) M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
        (∀m,P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
        (∀m,P.pair.alpha.character (E m)=eta (unitaryEquiv F K hquad a) M beta m) := by
  letI := (SourceStaircaseClassicalStructureR6.unitary_structure F K hquad a hClassical ha hq).1
  letI := (SourceStaircaseClassicalStructureR6.unitary_structure F K hquad a hClassical ha hq).2
  intro hOmega hLower chi hchi
  obtain ⟨hM,_,hbeta,P,hP,E,hE,htrace⟩ :=
    SourceUnipotentStaircaseConclusionsR6.unitary_source_selector h hb hJordan hUnip hres
      F K L hquad e a ha ht hm p hKL hClassical hq hOmega hLower
  obtain ⟨hM',hb',Q,hQ,E0,hE0,htrace0⟩ := transport_same (unitaryEquiv F K hquad a) theta chi
    (unitary_constituent_value h hb hJordan hUnip hres F K L hquad e a ha hGU p psi lam hstable chi hchi)
    M beta hM P E hE htrace
  exact ⟨hM',hb'.trans hbeta,Q,hQ.trans hP,E0,hE0,htrace0⟩
end Unitary
end Feit.SourceSingletonSelectorTransportR6
