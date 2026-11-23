import Feit.ActualScalarClassifiedCharactersR6
import Feit.SourceStableCosetParameterR6
import Feit.SourceUniformUnitaryConclusionsR6

/-! The original-rank canonical GU uniform branch of the type-A assembly.
The one weighted scalar orbit determines k, the literal source family and
bounded exponent. Every original SU constituent receives one actual
subgroup/beta and full-stabilizer matched cover with their exact common
trace and fields. No family comparison, total multiplicity, selected
character, value, field or automorphism supplement is supplied.
The one-orbit condition stays explicit; no quasi-isolation or geometric-rho
identification is asserted. Source: typea_assembly.tex22--35. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.ActualScalarUnitaryUniformConclusionR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open ActualSourceScalarLabelsR5 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformActualLabelsR6 OrdinaryUniformSelectorCoordinatesR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open OrdinaryUniformSelectorGeometryR6 SourceUnitaryMatchedCasesR6

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hGUunip : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hKostka : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

local instance finiteGU (n : ℕ) : Finite (standardGU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance finiteSU (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (n : ℕ) (hn : 3≤n) (hq : n=3 → 2<Nat.card F) (lam : UnitaryScalarLabels F L n)
  (hstairs : ∀ o, ∃ a, lam.val o=staircase a)
  (c : Lˣ) (hc : c ∈ support (weight L (inverseFrobenius F L) n.factorial n lam))
  (horbit : ∀ x ∈ support (weight L (inverseFrobenius F L) n.factorial n lam),
    c⁻¹*x ∈ stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))
  (hkcard : 2≤Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam)))
  (hSU : BrauerRealisationInput (standardSU F K hquad n))
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)
  (input : ComplementConjugacyInputR3.PublishedInput)

include hstairs hc horbit hkcard hSU hKL hClassical input hsep hq in
theorem original_uniform_conclusion :
    ∃ (k : ℕ) (hkpos : 0<k),
      letI : NeZero k := ⟨hkpos.ne'⟩
      ∃ (horder : k=Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam)))
        (a : ℕ) (ha : 0<a) (hkp : k.Coprime p)
        (hstable : Stable (inverseFrobenius F L) k c) (hrank : n=rank k a) (t : ℤ),
        0≤t ∧ t<(k:ℤ) ∧
        (psi c).val^(-(Nat.card F:ℤ)-1)=ScalarRootJoinCongruenceR3.primitiveUnit k^t ∧
        let rho0 := unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p psi
          (unitaryScalarLabel F L p psi k hkp c a ha hstable)
        let total := SourceUniformUnitaryMultiplicityR6.total_multiplicity_one
          h hb ht hs hdual homega hmon hJordan hGUunip hKostka F K L hquad e p psi k hkp c a ha hstable hGU
        let theta := OrdinarySelectedCharacterR6.selected (toGU F K hquad (rank k a))
          (Subgroup.subtype (unitaryUpper F K hquad k a)) rho0 (unitaryEta F K hquad k a p) total
        let r := Nat.gcd k (Nat.card F+1) / Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs
        letI : Group.IsPerfect (standardSU F K hquad (rank k a)) :=
          (hClassical F K hquad (rank k a) (by omega) (by intro he; exact hq (hrank.trans he))).1
        letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a)) :=
          (hClassical F K hquad (rank k a) (by omega) (by intro he; exact hq (hrank.trans he))).2
        ∀ (hOmega : BrauerRealisationInput (cover theta))
          (hLower : BrauerRealisationInput (coverLower theta (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p)))
          (chi : Irr (standardSU F K hquad n)),
          Irr.LiesAbove (toGU F K hquad n) chi
            (unitaryRho h hb hJordan hGU F K L hquad e n (by omega) p psi lam) →
          ∃ (U : Subgroup (standardSU F K hquad n)) (eta0 : Irr U)
            (hselect : characterInnerProduct (eta0 : U → ℂ)
              (chi.realization.representation.character ∘ U.subtype)=1),
            let M := originalLower U eta0
            let beta0 := SourceSelectorCoverR2.beta chi.realization.representation U eta0 hselect
            eta0.field=cyclotomicField p ∧
            Subgroup.center (standardSU F K hquad n)≤M ∧ M<⊤ ∧
            beta0.field=cyclotomicField r ⊔ cyclotomicField p ∧
            (∀ z : Subgroup.center (standardSU F K hquad n),
              beta0 (centerInclusion U eta0 z)/beta0 1=chi z.val/chi 1) ∧
            ∃ P : CyclotomicMatchedPairRealization (standardSU F K hquad n)
                chi.realization (automorphisms chi),
              ∃ E : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
                (∀ m, P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
                (∀ m, P.pair.alpha.character (E m)=beta0 m) ∧
                P.pair.alpha.field=chi.field ⊔ cyclotomicField p ∧
                P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p ∧
                (p=2 → chi.field=cyclotomicField r ∧ P.pair.alpha.field=cyclotomicField r) := by
  obtain ⟨a,ha,hlabel,hstable,hrank⟩ :=
    ActualScalarStaircaseClassificationR6.uniform_classification
      L (inverseFrobenius F L) n.factorial n lam (by omega) hstairs c hc horbit
  have hkp := stabilizer_order_coprime L (inverseFrobenius F L) n.factorial n lam (by omega) p
  generalize hkdef : Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))=k at hkcard hlabel hstable hrank hkp
  letI : NeZero k := ⟨by omega⟩
  have hr : n=rank k a := by simpa only [rank_eq] using hrank
  obtain ⟨t,ht0,htk,htc⟩ := SourceStableCosetParameterR6.unitary_exists_parameter L p psi k c F hstable
  refine ⟨k,by omega,rfl,a,ha,hkp,hstable,hr,t,ht0,htk,htc,?_⟩
  clear hrank
  subst n
  letI : Group.IsPerfect (standardSU F K hquad (rank k a)) := (hClassical F K hquad (rank k a) hn hq).1
  letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a)) := (hClassical F K hquad (rank k a) hn hq).2
  dsimp only
  intro hOmega hLower chi hAbove
  have he := ActualScalarSourceFamilyIdentificationR6.uniform_labels
    F L p psi (inverseFrobenius F L) k c hkp a ha hstable lam hlabel
  let rho0 := unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p psi
    (unitaryScalarLabel F L p psi k hkp c a ha hstable)
  have hi : Irr.LiesAbove (toGU F K hquad (rank k a)) chi rho0 := by
    simpa only [rho0,unitaryScalarLabel,he] using hAbove
  let total := SourceUniformUnitaryMultiplicityR6.total_multiplicity_one
    h hb ht hs hdual homega hmon hJordan hGUunip hKostka F K L hquad e p psi k hkp c a ha hstable hGU
  let theta := OrdinarySelectedCharacterR6.selected (toGU F K hquad (rank k a))
    (Subgroup.subtype (unitaryUpper F K hquad k a)) rho0 (unitaryEta F K hquad k a p) total
  have hp := OrdinarySelectedCharacterR6.selected_pairings (toGU F K hquad (rank k a))
    (Subgroup.subtype (unitaryUpper F K hquad k a)) rho0 (unitaryEta F K hquad k a p) total
  have h0 : Irr.LiesAbove (toGU F K hquad (rank k a)) theta rho0 := hp.1.trans_ne one_ne_zero
  have hreal := unitary_realization_multiplicity F K hquad k a p theta hp.2
  have hbeta := SourceUniformUnitaryGeneralBetaFieldsR6.beta_field_eq
    h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka hsep
    F K L hquad e p psi k hkp c a ha hstable t htc theta h0 hp.2 hkcard hSU input
  have hupper := SourceUniformSelectedFieldsR6.unitary_chi_field_le
    h hb hJordan hGU hsep F K L hquad e p psi k hkp hkcard c a ha hstable
    hSU t htc theta h0 hreal total
  have hfield : theta.field≤(unitaryBeta F K hquad k a p theta hp.2).field := hupper.trans (le_of_eq hbeta.symm)
  have hproduct := SourceUnitaryCanonicalSupplementR6.uniform_innerProduct
    h hb hJordan hGU F K L hquad e p psi k hkp c a ha hstable hsep theta hKL hn total h0 hp.2
  have hproper := (unitary_geometry F K hquad k a p hkcard (by omega)).2
  obtain ⟨g,hetaf,hselect,hbt,_,hproper',_,_,P,E,hE,htrace⟩ :=
    OrdinarySelectorMatchedTransportR6.every_constituent_source_selector
      (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (rank k a)) (toGU F K hquad (rank k a))
      (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad (rank k a))
      (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (rank k a))
      (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p) rho0 theta chi h0 hi
      hreal hproduct hproper hfield hOmega hLower
  have hjoin := SourceUniformAllConstituentFieldsR6.unitary_constituent_field_join
    h hb hJordan hGU hsep F K L hquad e p psi k hkp hkcard c a ha hstable hSU t htc total chi hi
  have hbf := hbt.symm.trans hbeta
  have hpa := SourceConstituentConclusionAssemblyR6.alpha_field_of_beta chi _ P E htrace
  refine ⟨_,_,hselect,hetaf.trans (unitary_eta_field F K hquad k a p hkcard (by omega)),
    center_le_originalLower _ _,hproper',hbf,?_,P,E,hE,htrace,
    hpa.trans (hbf.trans hjoin.symm),hpa.trans hbf,?_⟩
  · exact fun z => beta_normalized_center _ _ chi hselect z
  · intro hp2
    constructor
    · simpa only [hp2,FiniteAdditiveCharacterFieldR2.cyclotomic_two,sup_bot_eq] using hjoin
    · simpa only [hp2,FiniteAdditiveCharacterFieldR2.cyclotomic_two,sup_bot_eq] using hpa.trans hbf

end Feit.ActualScalarUnitaryUniformConclusionR6
