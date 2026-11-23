import Feit.ActualScalarClassifiedCharactersR6
import Feit.SourceSingletonSelectorTransportR6

/-! The original-rank GL singleton staircase branch. Actual scalar support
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
namespace Feit.ActualScalarLinearSingletonConclusionR6
open SourcePacketCriterionR6 ActualSourceScalarLabelsR5 FiniteMatrixPrimaryOrbitsR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6 WeightedScalarStabilizerR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformActualLabelsR6 SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open ActualScalarFamilyCharactersR6 CenteredUnipotentCharacterValuesR2

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hUnip : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hres : GreenUnipotentRestrictionInputR3.LinearUnipotentRestrictionInput h hb hJordan)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hm : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (hn : 3≤n) (lam : LinearScalarLabels F L n)
  (hstairs : ∀o,∃a,lam.val o=staircase a)
  (c : Lˣ) (hc : c∈support (weight L (scalarFrobenius F L) n.factorial n lam))
  (horbit : ∀x∈support (weight L (scalarFrobenius F L) n.factorial n lam),
    c⁻¹*x∈stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))
  (hkcard : Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))=1)
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)

include hstairs hc horbit hkcard hKL hClassical in
theorem original_singleton_conclusion :
    ∃ (a : ℕ) (ha : 2≤a) (hstable : Stable (scalarFrobenius F L) 1 c)
      (hrank : n=rank 1 a),
      let theta := SourceLinearStaircaseCharacterR3.character h hb hJordan hUnip hres F L a ha
      let M := SourceLinearStaircaseIsotypicR3.lower F (uniformLengths 1 a) p
      let beta := SourceLinearStaircaseIsotypicR3.beta F (uniformLengths 1 a) p theta
        (SourceLinearUnipotentStaircaseR3.original_multiplicity h hb hJordan hUnip hres ht hm F L p a ha)
      let e0 := (SourceSingletonStaircaseCoordinatesR6.linearEquiv F a).trans
        (linearSpecialRankEquiv F hrank).symm
      let M0 := upper e0 M
      let beta0 := eta e0 M beta
      letI : Group.IsPerfect (SourceLinearStaircaseIsotypicR3.Ambient F (uniformLengths 1 a)) :=
        (SourceStaircaseClassicalStructureR6.linear_structure F a hClassical ha).1
      letI : IsSimpleGroup (SourceLinearStaircaseIsotypicR3.Ambient F (uniformLengths 1 a) ⧸
        Subgroup.center (SourceLinearStaircaseIsotypicR3.Ambient F (uniformLengths 1 a))) :=
        (SourceStaircaseClassicalStructureR6.linear_structure F a hClassical ha).2
      ∀ (hOmega : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.cover a F theta))
        (hLower : BrauerRealisationInput (SourceLinearStaircaseSelectorR3.coverLower a F p theta))
        (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)),
        Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
          (linearRho h hb hJordan hGL F L n (by omega) p psi lam) →
        chi.field=⊥ ∧ M0<⊤ ∧ beta0.field=cyclotomicField p ∧
        ∃ P : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin n) F)
            chi.realization (automorphisms chi),
          P.pair.alpha.field=cyclotomicField p ∧
          ∃ E : M0 ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
            (∀m,P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
            (∀m,P.pair.alpha.character (E m)=beta0 m) := by
  obtain ⟨a,ha,hlabel,hstable,hrank⟩ :=
    ActualScalarStaircaseClassificationR6.uniform_classification
      L (scalarFrobenius F L) n.factorial n lam (by omega) hstairs c hc horbit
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
  letI := (SourceStaircaseClassicalStructureR6.linear_structure F a hClassical ha2).1
  letI := (SourceStaircaseClassicalStructureR6.linear_structure F a hClassical ha2).2
  dsimp only
  intro hOmega hLower chi hAbove
  have he := ActualScalarSourceFamilyIdentificationR6.uniform_labels
    F L p psi (scalarFrobenius F L) 1 c (by simp) a ha hstable lam hlabel
  have hi : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
      (linearRho h hb hJordan hGL F L (rank 1 a) (rank_pos ha) p psi
        (linearScalarLabel F L p psi 1 (by simp) c a ha hstable)) := by
    simpa only [linearScalarLabel,he] using hAbove
  have hf := SourceSingletonConstituentsR6.linear_constituent_field
    h hb hJordan hGL hUnip hres F L p psi c a ha hstable chi hi
  have hs := SourceSingletonSelectorTransportR6.linear_source_selector
    h hb hJordan hGL hUnip hres ht hm F L p psi c a ha2 hstable hKL hClassical
      hOmega hLower chi hi
  refine ⟨hf,?_⟩
  have he0 : (SourceSingletonStaircaseCoordinatesR6.linearEquiv F a).trans
      (linearSpecialRankEquiv F (rfl : rank 1 a=rank 1 a)).symm=
      SourceSingletonStaircaseCoordinatesR6.linearEquiv F a := by
    ext x
    rfl
  rw [he0]
  exact hs

end Feit.ActualScalarLinearSingletonConclusionR6
