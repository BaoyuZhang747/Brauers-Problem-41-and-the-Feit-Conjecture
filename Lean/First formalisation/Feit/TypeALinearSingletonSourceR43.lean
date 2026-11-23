import Feit.SourceLinearPublishedSingletonConclusionR6
import Feit.ComponentRealizationAssembly
import Feit.TypeASourceTransportR43

/-!
# The actual linear singleton-staircase branch satisfies prescribed-B source data

Current type-A proof, A1 singleton case (k=1): the retained native theorem
constructs the full-stabilizer realization for the same actual SL_n(F)
character below the specified published GL_n(F) character. This application
restricts that constructed witness to the prescribed nilpotent outer B and
retains its exact lower field Q(zeta_p). No branch realization, hfull or
source-condition conclusion is introduced as an input. The published Green,
Hall-Littlewood, Brauer and classical-structure hypotheses remain unchanged.
This is one A1 branch, not the whole type-A family.
-/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.TypeALinearSingletonSourceR43
open NormalizedLinearSourceCharacterInterfaceR6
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
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan
    (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 3≤n) (lam : LinearScalarLabels F L n)
  (rho : Irr ((Matrix (Fin n) (Fin n) F)ˣ))
  (hrho : rho=U.character n (by omega) lam)
  (hstairs : ∀o,∃a,lam.val o=staircase a)
  (c : Lˣ) (hc : c∈support (weight L (scalarFrobenius F L) n.factorial n lam))
  (horbit : ∀x∈support (weight L (scalarFrobenius F L) n.factorial n lam),
    c⁻¹*x∈stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))
  (hkcard : Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))=1)
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)

include hGL hE2 hrho hstairs hc horbit hkcard hKL hClassical in
theorem prescribed_source_data :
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
          rho →
        ∀ B : Subgroup (MulAut (Matrix.SpecialLinearGroup (Fin n) F) ⧸
            innerAutomorphisms (Matrix.SpecialLinearGroup (Fin n) F)),
          Group.IsNilpotent B →
          B ≤ chi.realization.automorphismStabilizer.map
            (outerAutomorphismMap (Matrix.SpecialLinearGroup (Fin n) F)) →
        chi.field=⊥ ∧ M0<⊤ ∧ beta0.field=cyclotomicField p ∧
        ∃ P : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin n) F)
            chi.realization (B.comap (outerAutomorphismMap (Matrix.SpecialLinearGroup (Fin n) F))),
          P.pair.alpha.field=cyclotomicField p := by
  obtain ⟨a, ha, hstable, hrank, hnative⟩ :=
    SourceLinearPublishedSingletonConclusionR6.published_singleton_conclusion
      h hb hJordan hGL hUnip hres ht hm F L p psi U hE2 n hn lam rho hrho
      hstairs c hc horbit hkcard hKL hClassical
  refine ⟨a, ha, hstable, hrank, ?_⟩
  dsimp only
  intro hOmega hLower chi hchi B _hnil hB
  obtain ⟨hchiField, hM, hbetaField, P, hPField, _⟩ := hnative hOmega hLower chi hchi
  let D := B.comap (outerAutomorphismMap (Matrix.SpecialLinearGroup (Fin n) F))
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

end Feit.TypeALinearSingletonSourceR43
