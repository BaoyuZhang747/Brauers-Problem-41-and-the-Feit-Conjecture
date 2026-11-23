import Feit.ActualScalarClassifiedCharactersR6
import Feit.SourceStableCosetParameterR6
import Feit.SourceUniformLinearConclusionsR6

/-! The original-rank canonical GL uniform branch of the type-A assembly.
The one weighted scalar orbit determines k, the literal source family and
bounded exponent. Every original SL constituent receives one actual
subgroup/beta and full-stabilizer matched cover with their exact common
trace and fields. No family comparison, total multiplicity, selected
character, value, field or automorphism supplement is supplied.
The one-orbit condition stays explicit; no quasi-isolation or geometric-rho
identification is asserted. Source: typea_assembly.tex22--35. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.ActualScalarLinearUniformConclusionR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open ActualSourceScalarLabelsR5 FiniteMatrixPrimaryOrbitsR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformActualLabelsR6 OrdinaryUniformSelectorCoordinatesR6
open SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open OrdinaryUniformSelectorGeometryR6 SourceLinearMatchedCasesR6

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGLunip : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hKostka : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (hn : 3≤n) (lam : LinearScalarLabels F L n)
  (hstairs : ∀ o, ∃ a, lam.val o=staircase a)
  (c : Lˣ) (hc : c ∈ support (weight L (scalarFrobenius F L) n.factorial n lam))
  (horbit : ∀ x ∈ support (weight L (scalarFrobenius F L) n.factorial n lam),
    c⁻¹*x ∈ stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))
  (hkcard : 2≤Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam)))
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin n) F))
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)
  (input : ComplementConjugacyInputR3.PublishedInput)

include hstairs hc horbit hkcard hSL hKL hClassical input hsep in
theorem original_uniform_conclusion :
    ∃ (k : ℕ) (hkpos : 0<k),
      letI : NeZero k := ⟨hkpos.ne'⟩
      ∃ (horder : k=Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam)))
        (a : ℕ) (ha : 0<a) (hkp : k.Coprime p)
        (hstable : Stable (scalarFrobenius F L) k c) (hrank : n=rank k a) (t : ℤ),
        0≤t ∧ t<(k:ℤ) ∧
        (psi c).val^((Nat.card F:ℤ)-1)=ScalarRootJoinCongruenceR3.primitiveUnit k^t ∧
        let rho0 := linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p psi
          (linearScalarLabel F L p psi k hkp c a ha hstable)
        let total := SourceUniformLinearMultiplicityOneR6.total_eta_multiplicity_one
          h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka F L p psi k hkp c a ha hstable
        let theta := OrdinarySelectedCharacterR6.selected Matrix.SpecialLinearGroup.toGL
          (Subgroup.subtype (linearUpper F k a)) rho0 (linearEta F k a p) total
        let r := Nat.gcd k (Nat.card F-1) / Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs
        letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a)) F) :=
          (hClassical F (rank k a) (by omega)).1
        letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a))) :=
          (hClassical F (rank k a) (by omega)).2
        ∀ (hOmega : BrauerRealisationInput (cover theta))
          (hLower : BrauerRealisationInput (coverLower theta (linearUpper F k a) (linearEta F k a p)))
          (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)),
          Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
            (linearRho h hb hJordan hGL F L n (by omega) p psi lam) →
          ∃ (U : Subgroup (Matrix.SpecialLinearGroup (Fin n) F)) (eta0 : Irr U)
            (hselect : characterInnerProduct (eta0 : U → ℂ)
              (chi.realization.representation.character ∘ U.subtype)=1),
            let M := originalLower U eta0
            let beta0 := SourceSelectorCoverR2.beta chi.realization.representation U eta0 hselect
            eta0.field=cyclotomicField p ∧
            Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)≤M ∧ M<⊤ ∧
            beta0.field=cyclotomicField r ⊔ cyclotomicField p ∧
            (∀ z : Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F),
              beta0 (centerInclusion U eta0 z)/beta0 1=chi z.val/chi 1) ∧
            ∃ P : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin n) F)
                chi.realization (automorphisms chi),
              ∃ E : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
                (∀ m, P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
                (∀ m, P.pair.alpha.character (E m)=beta0 m) ∧
                P.pair.alpha.field=chi.field ⊔ cyclotomicField p ∧
                P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p ∧
                (p=2 → chi.field=cyclotomicField r ∧ P.pair.alpha.field=cyclotomicField r) := by
  obtain ⟨a,ha,hlabel,hstable,hrank⟩ :=
    ActualScalarStaircaseClassificationR6.uniform_classification
      L (scalarFrobenius F L) n.factorial n lam (by omega) hstairs c hc horbit
  have hkp := stabilizer_order_coprime L (scalarFrobenius F L) n.factorial n lam (by omega) p
  generalize hkdef : Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))=k at hkcard hlabel hstable hrank hkp
  letI : NeZero k := ⟨by omega⟩
  have hr : n=rank k a := by simpa only [rank_eq] using hrank
  obtain ⟨t,ht0,htk,htc⟩ := SourceStableCosetParameterR6.linear_exists_parameter L p psi k c F hstable
  refine ⟨k,by omega,rfl,a,ha,hkp,hstable,hr,t,ht0,htk,htc,?_⟩
  clear hrank
  subst n
  letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a)) F) := (hClassical F (rank k a) hn).1
  letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a))) := (hClassical F (rank k a) hn).2
  dsimp only
  intro hOmega hLower chi hAbove
  have he := ActualScalarSourceFamilyIdentificationR6.uniform_labels
    F L p psi (scalarFrobenius F L) k c hkp a ha hstable lam hlabel
  let rho0 := linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p psi
    (linearScalarLabel F L p psi k hkp c a ha hstable)
  have hi : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho0 := by
    simpa only [rho0,linearScalarLabel,he] using hAbove
  let total := SourceUniformLinearMultiplicityOneR6.total_eta_multiplicity_one
    h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka F L p psi k hkp c a ha hstable
  let theta := OrdinarySelectedCharacterR6.selected Matrix.SpecialLinearGroup.toGL
    (Subgroup.subtype (linearUpper F k a)) rho0 (linearEta F k a p) total
  have hp := OrdinarySelectedCharacterR6.selected_pairings Matrix.SpecialLinearGroup.toGL
    (Subgroup.subtype (linearUpper F k a)) rho0 (linearEta F k a p) total
  have h0 : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL theta rho0 := hp.1.trans_ne one_ne_zero
  have hreal := linear_realization_multiplicity F k a p theta hp.2
  have hbeta := SourceUniformLinearGeneralBetaFieldsR6.beta_field_eq
    h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka hsep
    F L p psi k hkp c a ha hstable t htc theta h0 hp.2 hkcard hSL input
  have hupper := SourceUniformSelectedFieldsR6.linear_chi_field_le
    h hb hJordan hGL hsep F L p psi k hkp hkcard c a ha hstable
    hSL t htc theta h0 hreal total
  have hfield : theta.field≤(linearBeta F k a p theta hp.2).field := hupper.trans (le_of_eq hbeta.symm)
  have hproduct := OrdinaryLinearSupplementCoordinatesR6.uniform_full_innerProduct
    h hb hJordan hGL hsep hKL F L p psi k hkp c a ha hstable hn theta total h0 hp.2
  have hproper := (linear_geometry F k a p hkcard (by omega)).2
  obtain ⟨g,hetaf,hselect,hbt,_,hproper',_,_,P,E,hE,htrace⟩ :=
    OrdinarySelectorMatchedTransportR6.every_constituent_source_selector
      Matrix.GeneralLinearGroup.det Matrix.SpecialLinearGroup.toGL
      Matrix.SpecialLinearGroup.toGL_injective
      (GeneralLinearDeterminantQuotientR3.determinant_ker F (Fin (rank k a)))
      (linearUpper F k a) (linearEta F k a p) rho0 theta chi h0 hi
      hreal hproduct hproper hfield hOmega hLower
  have hjoin := SourceUniformAllConstituentFieldsR6.linear_constituent_field_join
    h hb hJordan hGL hsep F L p psi k hkp hkcard c a ha hstable hSL t htc total chi hi
  have hbf := hbt.symm.trans hbeta
  have hpa := SourceConstituentConclusionAssemblyR6.alpha_field_of_beta chi _ P E htrace
  refine ⟨_,_,hselect,hetaf.trans (linear_eta_field F k a p hkcard (by omega)),
    center_le_originalLower _ _,hproper',hbf,?_,P,E,hE,htrace,
    hpa.trans (hbf.trans hjoin.symm),hpa.trans hbf,?_⟩
  · exact fun z => beta_normalized_center _ _ chi hselect z
  · intro hp2
    constructor
    · simpa only [hp2,FiniteAdditiveCharacterFieldR2.cyclotomic_two,sup_bot_eq] using hjoin
    · simpa only [hp2,FiniteAdditiveCharacterFieldR2.cyclotomic_two,sup_bot_eq] using hpa.trans hbf

end Feit.ActualScalarLinearUniformConclusionR6
