import Feit.ActualScalarUnitarySingletonConclusionR6
import Feit.SourceUnitaryCharacterIdentificationR6

/-! Consumer of the exact registered GU U/E2 contract2585a7f1 and the
derived SourceUnitaryCharacterIdentificationR6.
The original published GU singleton staircase branch preserves SAME e/psi,
actual source coordinate system, original rank/field guards and SAME M/beta,
full-automorphism cover and intersection trace. The fixed published formula
and actual componentwise staircase self-transpose derive the canonical
comparison. No canonical comparison, total1, field or supplement premise
is supplied. The geometric case hypothesis remains explicit.
Source: typea_assembly.tex22--63 and the exact uniform/unequal source cases. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnitaryPublishedSingletonConclusionR6
open NormalizedUnitarySourceCharacterInterfaceR6
open SourcePacketCriterionR6 ActualSourceScalarLabelsR5 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6 WeightedScalarStabilizerR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformActualLabelsR6 SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open ActualScalarFamilyCharactersR6 CenteredUnipotentCharacterValuesR2

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hUnip : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hres : GreenUnipotentRestrictionInputR3.UnitaryUnipotentRestrictionInput h hb hJordan)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hm : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi
    (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)

local instance finiteSU (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (n : ℕ) (hn : 3≤n) (hq : n=3 → 2<Nat.card F) (lam : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n))
  (hrho : rho=U.character n (by omega) lam)
  (hstairs : ∀o,∃a,lam.val o=staircase a)
  (c : Lˣ) (hc : c∈support (weight L (inverseFrobenius F L) n.factorial n lam))
  (horbit : ∀x∈support (weight L (inverseFrobenius F L) n.factorial n lam),
    c⁻¹*x∈stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))
  (hkcard : Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))=1)
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)

include hGU hE2 hrho hstairs hc horbit hkcard hKL hClassical hq in
theorem published_singleton_conclusion :
    ∃ (a : ℕ) (ha : 2≤a) (hstable : Stable (inverseFrobenius F L) 1 c)
      (hrank : n=rank 1 a),
      let theta := SourceUnitaryUnipotentStaircaseR3.character h hb hJordan hUnip hres F K L hquad e a ha
      let M := StandardUnitaryStaircaseIsotypicR3.lower F K hquad (uniformLengths 1 a) p
      let beta := StandardUnitaryStaircaseIsotypicR3.beta F K hquad (uniformLengths 1 a) p theta
        (SourceUnitaryUnipotentStaircaseR3.multiplicity_one h hb hJordan hUnip hres F K L hquad e a ha ht hm p)
      let e0 := (SourceSingletonStaircaseCoordinatesR6.unitaryEquiv F K hquad a).trans
        (unitarySpecialRankEquiv F K hquad hrank).symm
      let M0 := upper e0 M
      let beta0 := eta e0 M beta
      letI : Group.IsPerfect (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths 1 a)) :=
        (SourceStaircaseClassicalStructureR6.unitary_structure F K hquad a hClassical ha (by intro hd; exact hq (hrank.trans ((SourceSingletonStaircaseCoordinatesR6.rank_one a).trans hd)))).1
      letI : IsSimpleGroup (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths 1 a) ⧸
        Subgroup.center (StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths 1 a))) :=
        (SourceStaircaseClassicalStructureR6.unitary_structure F K hquad a hClassical ha (by intro hd; exact hq (hrank.trans ((SourceSingletonStaircaseCoordinatesR6.rank_one a).trans hd)))).2
      ∀ (hOmega : BrauerRealisationInput (SourceUnitaryStaircaseSelectorR3.cover a F K hquad theta))
        (hLower : BrauerRealisationInput (SourceUnitaryStaircaseSelectorR3.coverLower a F K hquad p theta))
        (chi : Irr (standardSU F K hquad n)),
        Irr.LiesAbove (toGU F K hquad n) chi
          rho →
        chi.field=⊥ ∧ M0<⊤ ∧ beta0.field=cyclotomicField p ∧
        ∃ P : CyclotomicMatchedPairRealization (standardSU F K hquad n)
            chi.realization (automorphisms chi),
          P.pair.alpha.field=cyclotomicField p ∧
          ∃ E : M0 ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
            (∀m,P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
            (∀m,P.pair.alpha.character (E m)=beta0 m) := by
  have he := SourceUnitaryCharacterIdentificationR6.original_staircase_eq
    h hb hJordan hGU F K L hquad e hGrove p psi U hE2 n (by omega) lam rho hrho hstairs
  rw [he]
  exact ActualScalarUnitarySingletonConclusionR6.original_singleton_conclusion
    h hb hJordan hGU hUnip hres ht hm F K L hquad e p psi n hn hq lam hstairs c hc horbit hkcard hKL hClassical

end Feit.SourceUnitaryPublishedSingletonConclusionR6
