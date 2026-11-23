import Feit.ActualScalarClassifiedCharactersR6
import Feit.SourceStableCosetParameterR6
import Feit.SourceUnequalUnitaryConclusionsR6

/-! Original-rank canonical GU unequal branch of the type-A assembly.
The actual graph-fixed two-coset label derives its full stabilizer order,
ordered staircase sizes, odd characteristic, source rank and bounded exponent.
Every original constituent receives the SAME actual subgroup/beta and full
automorphism matched cover, with exact intersection trace and normalized
central restriction. No family comparison, multiplicity, field or supplement
is supplied. The graph-fixed two-coset condition remains explicit; no
geometric-rho or exhaustive type-A classification is asserted.
Source: typea_assembly.tex39--63; unequal_staircases.tex232--247. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.ActualScalarUnitaryUnequalConclusionR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open ActualSourceScalarLabelsR5 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open SourcePacketTwoColourR6 OrdinaryUnequalSelectorCoordinatesR6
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

variable (n : ℕ) (hn : 3≤n) (lam : UnitaryScalarLabels F L n)
  (hstairs : ∀ o, ∃ a, lam.val o=staircase a)
  (z c d : Lˣ)
  (hc : c ∈ support (weight L (inverseFrobenius F L) n.factorial n lam))
  (hd : d ∈ support (weight L (inverseFrobenius F L) n.factorial n lam))
  (hne : c⁻¹*d ∉ stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))
  (hgraph : ∀ x ∈ support (weight L (inverseFrobenius F L) n.factorial n lam),
    graphFixed (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam)) z x)
  (hSU : BrauerRealisationInput (standardSU F K hquad n))
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)
  (input : ComplementConjugacyInputR3.PublishedInput)

include hstairs hc hd hne hgraph hSU hKL hClassical input hsep in
theorem original_unequal_conclusion :
    ∃ (k : ℕ) (hkpos : 0<k),
      letI : NeZero k := ⟨hkpos.ne'⟩
      ∃ (horder : k=Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam)))
        (c0 : Lˣ) (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a)
        (h2kp : (2*k).Coprime p)
        (hstable : Stable (inverseFrobenius F L) k c0) (hrank : n=rank k a b) (t : ℤ),
        Odd (Nat.card F) ∧ 0≤t ∧ t<(k:ℤ) ∧
        (psi c0).val^(-(Nat.card F:ℤ)-1)=ScalarRootJoinCongruenceR3.primitiveUnit k^t ∧
        let rho0 := unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbpos) p psi
          (unitaryScalarLabel F L p psi k h2kp c0 a b ha hbpos hstable)
        let total := SourceUnequalUnitaryMultiplicityR6.total_multiplicity_one
          h hb ht hs hdual homega hmon hJordan hGUunip hKostka F K L hquad e p psi k h2kp c0 a b ha hbpos hab hstable hGU
        let theta := OrdinarySelectedCharacterR6.selected (toGU F K hquad (rank k a b))
          (Subgroup.subtype (unitaryUpper F K hquad k a b hab)) rho0 (unitaryEta F K hquad k a b hab p) total
        let r := Nat.gcd k (Nat.card F+1) / Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs
        letI : Group.IsPerfect (standardSU F K hquad (rank k a b)) :=
          (hClassical F K hquad (rank k a b) (by omega) (by intro he; have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four hkpos hbpos hab; omega)).1
        letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a b)) :=
          (hClassical F K hquad (rank k a b) (by omega) (by intro he; have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four hkpos hbpos hab; omega)).2
        ∀ (hOmega : BrauerRealisationInput (cover theta))
          (hLower : BrauerRealisationInput (coverLower theta (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p)))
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
                P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p := by
  obtain ⟨c0,a,b,hbpos,hab,hlabel,hstable,hrank⟩ :=
    ActualScalarStaircaseClassificationR6.unequal_classification
      L (inverseFrobenius F L) n.factorial n lam (by omega) hstairs z c d hc hd hne hgraph
  have ha : 0<a := lt_trans hbpos hab
  have hpos := stabilizer_order_pos L (inverseFrobenius F L) n.factorial n lam (by omega)
  have hkp := stabilizer_order_coprime L (inverseFrobenius F L) n.factorial n lam (by omega) p
  have h2kp := ActualScalarUnequalGuardsR6.two_order_coprime
    L (inverseFrobenius F L) n.factorial n lam (by omega) z c d hc hd hne hgraph p
  have hq := ActualScalarUnequalGuardsR6.base_card_odd
    L (inverseFrobenius F L) n.factorial n lam (by omega) z c d hc hd hne hgraph p F
  generalize hkdef : Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))=k at hpos hkp h2kp hlabel hstable hrank
  letI : NeZero k := ⟨hpos.ne'⟩
  have hr : n=rank k a b := by simpa only [rank_eq] using hrank
  obtain ⟨t,ht0,htk,htc⟩ := SourceStableCosetParameterR6.unitary_exists_parameter L p psi k c0 F hstable
  refine ⟨k,hpos,rfl,c0,a,b,ha,hbpos,hab,h2kp,hstable,hr,t,hq,ht0,htk,htc,?_⟩
  clear hrank
  subst n
  letI : Group.IsPerfect (standardSU F K hquad (rank k a b)) := (hClassical F K hquad (rank k a b) hn (fun _ => SourceUnequalFieldParametersR6.card_gt_two F hq)).1
  letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a b)) := (hClassical F K hquad (rank k a b) hn (fun _ => SourceUnequalFieldParametersR6.card_gt_two F hq)).2
  dsimp only
  intro hOmega hLower chi hAbove
  have he := ActualScalarSourceFamilyIdentificationR6.unequal_labels
    F L p psi (inverseFrobenius F L) k c0 h2kp a b ha hbpos hstable lam hlabel
  let rho0 := unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbpos) p psi
    (unitaryScalarLabel F L p psi k h2kp c0 a b ha hbpos hstable)
  have hi : Irr.LiesAbove (toGU F K hquad (rank k a b)) chi rho0 := by
    simpa only [rho0,unitaryScalarLabel,he] using hAbove
  let total := SourceUnequalUnitaryMultiplicityR6.total_multiplicity_one
    h hb ht hs hdual homega hmon hJordan hGUunip hKostka F K L hquad e p psi k h2kp c0 a b ha hbpos hab hstable hGU
  let theta := OrdinarySelectedCharacterR6.selected (toGU F K hquad (rank k a b))
    (Subgroup.subtype (unitaryUpper F K hquad k a b hab)) rho0 (unitaryEta F K hquad k a b hab p) total
  have hp := OrdinarySelectedCharacterR6.selected_pairings (toGU F K hquad (rank k a b))
    (Subgroup.subtype (unitaryUpper F K hquad k a b hab)) rho0 (unitaryEta F K hquad k a b hab p) total
  have h0 : Irr.LiesAbove (toGU F K hquad (rank k a b)) theta rho0 := hp.1.trans_ne one_ne_zero
  have hreal := unitary_realization_multiplicity F K hquad k a b hab p theta hp.2
  have hbeta := SourceUnequalUnitaryGeneralBetaFieldsR6.beta_field_eq
    h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka hsep
    F K L hquad e p psi k hkp hq c0 a b ha hbpos hab hstable t htc theta h0 hp.2 hSU input
  have hupper := SourceUnequalSelectedFieldsR6.unitary_chi_field_le
    h hb hJordan hGU hsep F K L hquad e p psi k h2kp c0 a b ha hbpos hab hstable
    hSU t htc theta h0 hreal total
  have hfield : theta.field≤(unitaryBeta F K hquad k a b hab p theta hp.2).field := hupper.trans (le_of_eq hbeta.symm)
  have hproduct := SourceUnitaryCanonicalSupplementR6.unequal_innerProduct
    h hb hJordan hGU F K L hquad e p psi k h2kp c0 a b ha hbpos hab hstable hsep theta hKL hn total h0 hp.2
  have hproper := (unitary_geometry F K hquad k a b hab p (NeZero.pos k) hbpos).2
  obtain ⟨g,hetaf,hselect,hbt,_,hproper',_,_,P,E,hE,htrace⟩ :=
    OrdinarySelectorMatchedTransportR6.every_constituent_source_selector
      (StandardUnitaryDeterminantQuotientR3.determinantHom F K hquad (rank k a b)) (toGU F K hquad (rank k a b))
      (UnitaryDeterminantRestrictionR4.toGU_injective F K hquad (rank k a b))
      (StandardUnitaryDeterminantQuotientR3.determinantHom_ker F K hquad (rank k a b))
      (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p) rho0 theta chi h0 hi
      hreal hproduct hproper hfield hOmega hLower
  have hjoin := SourceUnequalAllConstituentFieldsR6.unitary_constituent_field_join
    h hb hJordan hGU hsep F K L hquad e p psi k h2kp c0 a b ha hbpos hab hstable hSU t htc total chi hi
  have hbf := hbt.symm.trans hbeta
  have hpa := SourceConstituentConclusionAssemblyR6.alpha_field_of_beta chi _ P E htrace
  refine ⟨_,_,hselect,hetaf.trans (unitary_eta_field F K hquad k a b hab p (NeZero.pos k) hbpos),
    center_le_originalLower _ _,hproper',hbf,?_,P,E,hE,htrace,
    hpa.trans (hbf.trans hjoin.symm),hpa.trans hbf⟩
  exact fun z => beta_normalized_center _ _ chi hselect z

end Feit.ActualScalarUnitaryUnequalConclusionR6
