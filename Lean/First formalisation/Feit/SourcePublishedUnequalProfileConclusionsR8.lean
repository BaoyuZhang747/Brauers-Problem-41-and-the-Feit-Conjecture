import Feit.SourceLinearPublishedUnequalConclusionR6
import Feit.SourceUnitaryPublishedUnequalConclusionR6
import Feit.ScalarStaircaseFamilyApplicabilityR6

/- The literal unequal profile at the SAME original rank implies the
graph-fixed two-coset applicability conditions. The actual non-one-orbit
hypothesis supplies a second supported coset; no prime-to-characteristic
order, source exponent, canonical comparison or field conclusion is assumed.
The existing published source theorem then retains its SAME subgroup, beta,
central restriction, full-Aut matched cover and exact intersection trace. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace Feit.SourcePublishedUnequalProfileConclusionsR8
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6

private theorem profile_geometry {L : Type*} [Field L] (phi : MulAut Lˣ)
    (d n : ℕ) [Finite (fixedTorus phi d)] (lam : ScalarLabels L phi d n)
    (k : ℕ) (c0 : Lˣ) (a0 b0 : ℕ) (hb0 : 0<b0) (hba : b0<a0)
    (hprofile : pointLabel L phi d n lam=scalarColour k c0 a0 b0)
    (hnot : ¬∃c : Lˣ,c∈support (weight L phi d n lam) ∧
      ∀x∈support (weight L phi d n lam),c⁻¹*x∈stabilizer (weight L phi d n lam)) :
    (∀o,∃a,lam.val o=staircase a) ∧
    c0∈support (weight L phi d n lam) ∧
    (∃c1 : Lˣ,c1∈support (weight L phi d n lam) ∧
      c0⁻¹*c1∉stabilizer (weight L phi d n lam)) ∧
    (∀x∈support (weight L phi d n lam),
      graphFixed (stabilizer (weight L phi d n lam)) (c0^2) x) := by
  have ha0 := lt_trans hb0 hba
  have hw : weight L phi d n lam=(fun x => (scalarColour k c0 a0 b0 x).card) :=
    congrArg (fun f : Lˣ → YoungDiagram => fun x => (f x).card) hprofile
  have hc : c0∈support (weight L phi d n lam) := by
    rw [hw,ScalarStaircaseFamilyApplicabilityR6.unequal_support k c0 a0 b0 ha0 hb0]
    exact ScalarCosetStabilizerR3.self_mem_support _ _
  refine ⟨?_,hc,?_,?_⟩
  · intro o
    rw [←pointLabel_orbit L phi d n lam o,congrFun hprofile o.val.out.val]
    unfold scalarColour
    split
    · exact ⟨a0,rfl⟩
    · split
      · exact ⟨b0,rfl⟩
      · refine ⟨0,?_⟩
        apply YoungDiagram.ext
        simp [staircase]
  · have hn : ¬∀x∈support (weight L phi d n lam),
        c0⁻¹*x∈stabilizer (weight L phi d n lam) := fun hall => hnot ⟨c0,hc,hall⟩
    obtain ⟨c1,hc1⟩ := not_forall.mp hn
    exact ⟨c1,Classical.not_imp.mp hc1⟩
  · rw [hw,ScalarStaircaseFamilyApplicabilityR6.unequal_support k c0 a0 b0 ha0 hb0,
      ScalarStaircaseFamilyApplicabilityR6.unequal_stabilizer k c0 a0 b0 ha0 (Ne.symm (Nat.ne_of_lt hba))]
    exact fun x hx => ScalarStaircaseFamilyApplicabilityR6.graph_fixed_double_coset k c0 x hx

end Feit.SourcePublishedUnequalProfileConclusionsR8

namespace Feit.SourcePublishedUnequalProfileConclusionsR8.Linear
open NormalizedLinearSourceCharacterInterfaceR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open ActualSourceScalarLabelsR5 FiniteMatrixPrimaryOrbitsR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open SourcePacketTwoColourR6 OrdinaryUnequalSelectorCoordinatesR6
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
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan
    (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 3≤n) (lam : LinearScalarLabels F L n)
  (rho : Irr ((Matrix (Fin n) (Fin n) F)ˣ))
  (hrho : rho=U.character n (by omega) lam)
  (c0 : Lˣ) (a0 b0 : ℕ) (hb0 : 0<b0) (hba : b0<a0)
  (hprofile : pointLabel L (scalarFrobenius F L) n.factorial n lam=
    scalarColour (Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))) c0 a0 b0)
  (hnot : ¬∃c : Lˣ,c∈support (weight L (scalarFrobenius F L) n.factorial n lam) ∧
    ∀x∈support (weight L (scalarFrobenius F L) n.factorial n lam),c⁻¹*x∈stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin n) F))
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)
  (input : ComplementConjugacyInputR3.PublishedInput)

include hGL hE2 hrho hb0 hba hprofile hnot hSL hKL hClassical input hsep in
theorem unequal_profile_conclusion :
    ∃ (k : ℕ) (hkpos : 0<k),
      letI : NeZero k := ⟨hkpos.ne'⟩
      ∃ (horder : k=Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam)))
        (c0 : Lˣ) (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a)
        (h2kp : (2*k).Coprime p)
        (hstable : Stable (scalarFrobenius F L) k c0) (hrank : n=rank k a b) (t : ℤ),
        Odd (Nat.card F) ∧ 0≤t ∧ t<(k:ℤ) ∧
        (psi c0).val^((Nat.card F:ℤ)-1)=ScalarRootJoinCongruenceR3.primitiveUnit k^t ∧
        let rho0 := linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbpos) p psi
          (linearScalarLabel F L p psi k h2kp c0 a b ha hbpos hstable)
        let total := SourceUnequalLinearMultiplicityOneR6.total_eta_multiplicity_one
          h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka F L p psi k h2kp c0 a b ha hbpos hab hstable
        let theta := OrdinarySelectedCharacterR6.selected Matrix.SpecialLinearGroup.toGL
          (Subgroup.subtype (linearUpper F k a b hab)) rho0 (linearEta F k a b hab p) total
        let r := Nat.gcd k (Nat.card F-1) / Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs
        letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) :=
          (hClassical F (rank k a b) (by omega)).1
        letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a b))) :=
          (hClassical F (rank k a b) (by omega)).2
        ∀ (hOmega : BrauerRealisationInput (cover theta))
          (hLower : BrauerRealisationInput (coverLower theta (linearUpper F k a b hab) (linearEta F k a b hab p)))
          (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)),
          Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
            rho →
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
                P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p := by
  obtain ⟨hstairs,hc,hex,hgraph⟩ :=
    SourcePublishedUnequalProfileConclusionsR8.profile_geometry (scalarFrobenius F L)
      n.factorial n lam (Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))) c0 a0 b0 hb0 hba hprofile hnot
  obtain ⟨c1,hc1,hne⟩ := hex
  exact SourceLinearPublishedUnequalConclusionR6.published_unequal_conclusion
    h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka hsep
    F L p psi U hE2 n hn lam rho hrho hstairs (c0^2) c0 c1 hc hc1 hne hgraph
    hSL hKL hClassical input

end Feit.SourcePublishedUnequalProfileConclusionsR8.Linear

namespace Feit.SourcePublishedUnequalProfileConclusionsR8.Unitary
open NormalizedUnitarySourceCharacterInterfaceR6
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
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi
    (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)

local instance finiteGU (n : ℕ) : Finite (standardGU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance finiteSU (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (n : ℕ) (hn : 3≤n) (lam : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n))
  (hrho : rho=U.character n (by omega) lam)
  (c0 : Lˣ) (a0 b0 : ℕ) (hb0 : 0<b0) (hba : b0<a0)
  (hprofile : pointLabel L (inverseFrobenius F L) n.factorial n lam=
    scalarColour (Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))) c0 a0 b0)
  (hnot : ¬∃c : Lˣ,c∈support (weight L (inverseFrobenius F L) n.factorial n lam) ∧
    ∀x∈support (weight L (inverseFrobenius F L) n.factorial n lam),c⁻¹*x∈stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))
  (hSU : BrauerRealisationInput (standardSU F K hquad n))
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)
  (input : ComplementConjugacyInputR3.PublishedInput)

include hGU hE2 hrho hb0 hba hprofile hnot hSU hKL hClassical input hsep in
theorem unequal_profile_conclusion :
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
            rho →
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
  obtain ⟨hstairs,hc,hex,hgraph⟩ :=
    SourcePublishedUnequalProfileConclusionsR8.profile_geometry (inverseFrobenius F L)
      n.factorial n lam (Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))) c0 a0 b0 hb0 hba hprofile hnot
  obtain ⟨c1,hc1,hne⟩ := hex
  exact SourceUnitaryPublishedUnequalConclusionR6.published_unequal_conclusion
    h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka hsep
    F K L hquad e hGrove p psi U hE2 n hn lam rho hrho hstairs (c0^2) c0 c1 hc hc1 hne hgraph
    hSU hKL hClassical input

end Feit.SourcePublishedUnequalProfileConclusionsR8.Unitary
