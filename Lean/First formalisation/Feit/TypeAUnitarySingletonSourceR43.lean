import Feit.SourceUnitaryPublishedSingletonConclusionR6
import Feit.ComponentRealizationAssembly
import Feit.TypeASourceTransportR43

/-!
# The actual unitary singleton-staircase branch satisfies prescribed-B source data

Current type-A proof, A1 singleton case (k=1), unitary sign: the retained
native published GU theorem constructs a full-stabilizer realization for the
same original SU character. This application retains the exact finite-field
embedding, rank-three field guard, chosen upper/lower models and p-field
while restricting to the prescribed nilpotent outer B. No realization,
hfull or source condition is assumed. Other type-A branches remain separate.
-/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.TypeAUnitarySingletonSourceR43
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
theorem prescribed_source_data :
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
        ∀ B : Subgroup (MulAut (standardSU F K hquad n) ⧸
            innerAutomorphisms (standardSU F K hquad n)),
          Group.IsNilpotent B →
          B ≤ chi.realization.automorphismStabilizer.map
            (outerAutomorphismMap (standardSU F K hquad n)) →
        chi.field=⊥ ∧ M0<⊤ ∧ beta0.field=cyclotomicField p ∧
        ∃ P : CyclotomicMatchedPairRealization (standardSU F K hquad n)
            chi.realization (B.comap (outerAutomorphismMap (standardSU F K hquad n))),
          P.pair.alpha.field=cyclotomicField p := by
  obtain ⟨a, ha, hstable, hrank, hnative⟩ :=
    SourceUnitaryPublishedSingletonConclusionR6.published_singleton_conclusion
      h hb hJordan hGU hUnip hres ht hm F K L hquad e hGrove p psi U hE2
      n hn hq lam rho hrho hstairs c hc horbit hkcard hKL hClassical
  refine ⟨a, ha, hstable, hrank, ?_⟩
  dsimp only
  intro hOmega hLower chi hchi B _hnil hB
  obtain ⟨hchiField, hM, hbetaField, P, hPField, _⟩ := hnative hOmega hLower chi hchi
  let D := B.comap (outerAutomorphismMap (standardSU F K hquad n))
  have hD : D ≤ automorphisms chi := by
    intro b hb
    apply (Irr.automorphism_eq_self_iff b chi).mpr
    have hfixed := ((chi.realization.outer_subgroup_le_stabilizer_image_iff B).mp hB) hb
    intro x
    simpa only [Irr.realization_character] using hfixed x
  let Q := P.restrictTo D hD (TypeASourceTransportR43.inner_mem_outer_preimage B)
  have hQField : Q.pair.alpha.field = P.pair.alpha.field :=
    P.pair.restrict_alpha_field (P.fullActionPreimage D)
      (P.normal_le_fullActionPreimage D (TypeASourceTransportR43.inner_mem_outer_preimage B))
  exact ⟨hchiField, hM, hbetaField, Q, hQField.trans hPField⟩

end Feit.TypeAUnitarySingletonSourceR43
