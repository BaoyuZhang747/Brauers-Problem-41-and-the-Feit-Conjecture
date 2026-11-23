import Feit.ActualScalarLinearSingletonConclusionR6
import Feit.SourceLinearCharacterIdentificationR6

/-! The original published GL singleton staircase branch.
The fixed published U/E2 value formula and actual componentwise staircase
self-transpose identify the original rho with the canonical formula character.
The existing original-rank construction then supplies the SAME lower subgroup,
beta, full-automorphism matched cover and intersection trace, with their fields.
There is no supplied canonical-character comparison, total multiplicity,
selected character, field equality or automorphism supplement. The actual
one-orbit / graph-fixed geometric case hypothesis stays explicit.
Source: typea_assembly.tex22--63; uniform_staircases.tex and
unequal_staircases.tex232--247. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.SourceLinearPublishedSingletonConclusionR6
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
theorem published_singleton_conclusion :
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
        chi.field=⊥ ∧ M0<⊤ ∧ beta0.field=cyclotomicField p ∧
        ∃ P : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin n) F)
            chi.realization (automorphisms chi),
          P.pair.alpha.field=cyclotomicField p ∧
          ∃ E : M0 ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
            (∀m,P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
            (∀m,P.pair.alpha.character (E m)=beta0 m) := by
  have he := SourceLinearCharacterIdentificationR6.original_staircase_eq
    h hb hJordan hGL F L p psi U hE2 n (by omega) lam rho hrho hstairs
  rw [he]
  exact ActualScalarLinearSingletonConclusionR6.original_singleton_conclusion
    h hb hJordan hGL hUnip hres ht hm F L p psi n hn lam hstairs c hc horbit hkcard hKL hClassical

end Feit.SourceLinearPublishedSingletonConclusionR6
