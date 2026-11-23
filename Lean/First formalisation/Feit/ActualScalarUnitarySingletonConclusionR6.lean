import Feit.ActualScalarClassifiedCharactersR6
import Feit.SourceSingletonSelectorTransportR6

/-! The original-rank GU singleton staircase branch. Actual scalar support
classification and stabilizer order one identify the SAME original character
with the source singleton family. Every original constituent is rational and
receives the transported original staircase subgroup/beta and full-Aut cover.
All rank/character comparisons are derived; exact original cover Brauer
inputs remain. Source: typea_assembly.tex33--37 and the unipotent staircase
case in uniform_staircases.tex. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.ActualScalarUnitarySingletonConclusionR6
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
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

local instance finiteSU (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (n : ℕ) (hn : 3≤n) (hq : n=3 → 2<Nat.card F) (lam : UnitaryScalarLabels F L n)
  (hstairs : ∀o,∃a,lam.val o=staircase a)
  (c : Lˣ) (hc : c∈support (weight L (inverseFrobenius F L) n.factorial n lam))
  (horbit : ∀x∈support (weight L (inverseFrobenius F L) n.factorial n lam),
    c⁻¹*x∈stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))
  (hkcard : Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))=1)
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)

include hstairs hc horbit hkcard hKL hClassical hq in
theorem original_singleton_conclusion :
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
          (unitaryRho h hb hJordan hGU F K L hquad e n (by omega) p psi lam) →
        chi.field=⊥ ∧ M0<⊤ ∧ beta0.field=cyclotomicField p ∧
        ∃ P : CyclotomicMatchedPairRealization (standardSU F K hquad n)
            chi.realization (automorphisms chi),
          P.pair.alpha.field=cyclotomicField p ∧
          ∃ E : M0 ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
            (∀m,P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
            (∀m,P.pair.alpha.character (E m)=beta0 m) := by
  obtain ⟨a,ha,hlabel,hstable,hrank⟩ :=
    ActualScalarStaircaseClassificationR6.uniform_classification
      L (inverseFrobenius F L) n.factorial n lam (by omega) hstairs c hc horbit
  rw [hkcard] at hlabel hstable hrank
  have ha2 : 2≤a := by
    by_contra hh
    have he : a=1 := by omega
    subst a
    norm_num at hrank
    omega
  have hr : n=rank 1 a := by simpa only [rank_eq] using hrank
  refine ⟨a,ha2,hstable,hr,?_⟩
  clear hrank
  subst n
  have hq0 : StaircaseInductionRestrictionR3.dimension a=3 → 2<Nat.card F :=
    fun hd => hq ((SourceSingletonStaircaseCoordinatesR6.rank_one a).trans hd)
  letI := (SourceStaircaseClassicalStructureR6.unitary_structure F K hquad a hClassical ha2 hq0).1
  letI := (SourceStaircaseClassicalStructureR6.unitary_structure F K hquad a hClassical ha2 hq0).2
  dsimp only
  intro hOmega hLower chi hAbove
  have he := ActualScalarSourceFamilyIdentificationR6.uniform_labels
    F L p psi (inverseFrobenius F L) 1 c (by simp) a ha hstable lam hlabel
  have hi : Irr.LiesAbove (toGU F K hquad (rank 1 a)) chi
      (unitaryRho h hb hJordan hGU F K L hquad e (rank 1 a) (rank_pos ha) p psi
        (unitaryScalarLabel F L p psi 1 (by simp) c a ha hstable)) := by
    simpa only [unitaryScalarLabel,he] using hAbove
  have hf := SourceSingletonConstituentsR6.unitary_constituent_field
    h hb hJordan hGU hUnip hres F K L hquad e p psi c a ha hstable chi hi
  have hs := SourceSingletonSelectorTransportR6.unitary_source_selector
    h hb hJordan hGU hUnip hres ht hm F K L hquad e p psi c a ha2 hstable hKL hClassical hq0
      hOmega hLower chi hi
  refine ⟨hf,?_⟩
  have he0 : (SourceSingletonStaircaseCoordinatesR6.unitaryEquiv F K hquad a).trans
      (unitarySpecialRankEquiv F K hquad (rfl : rank 1 a=rank 1 a)).symm=
      SourceSingletonStaircaseCoordinatesR6.unitaryEquiv F K hquad a := by
    ext x
    rfl
  rw [he0]
  exact hs

end Feit.ActualScalarUnitarySingletonConclusionR6
