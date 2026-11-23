import Feit.SourceUnitaryPublishedUniformConclusionR6
import Feit.ComponentRealizationAssembly
import Feit.TypeASourceTransportR43

/-!
# The actual unitary uniform-staircase branch at prescribed outer B

Current type-A proof, uniform k >= 2: the retained published-character
endpoint constructs the full-stabilizer matched witness for the same original
chi. Restrict that witness to the full preimage of the prescribed outer B.
The original scalar parameters k, a, t and r, both lower-field formulas, and
the sharper p = 2 conclusion are retained. No branch realization or source
condition is assumed. The native one-orbit and staircase case assumptions
remain explicit; exhaustion of all type-A cases is a separate obligation.
-/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.TypeAUnitaryUniformSourceR43
open NormalizedUnitarySourceCharacterInterfaceR6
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

variable (n : ℕ) (hn : 3≤n) (hq : n=3 → 2<Nat.card F) (lam : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n))
  (hrho : rho=U.character n (by omega) lam)
  (hstairs : ∀ o, ∃ a, lam.val o=staircase a)
  (c : Lˣ) (hc : c ∈ support (weight L (inverseFrobenius F L) n.factorial n lam))
  (horbit : ∀ x ∈ support (weight L (inverseFrobenius F L) n.factorial n lam),
    c⁻¹*x ∈ stabilizer (weight L (inverseFrobenius F L) n.factorial n lam))
  (hkcard : 2≤Nat.card (stabilizer (weight L (inverseFrobenius F L) n.factorial n lam)))
  (hSU : BrauerRealisationInput (standardSU F K hquad n))
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)
  (input : ComplementConjugacyInputR3.PublishedInput)

include hGU hE2 hrho hstairs hc horbit hkcard hSU hKL hClassical input hsep hq in
theorem prescribed_source_data :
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
            rho →
          ∀ B : Subgroup (MulAut (standardSU F K hquad n) ⧸ innerAutomorphisms (standardSU F K hquad n)),
            Group.IsNilpotent B →
            B ≤ chi.realization.automorphismStabilizer.map (outerAutomorphismMap (standardSU F K hquad n)) →
          ∃ P : CyclotomicMatchedPairRealization (standardSU F K hquad n) chi.realization
              (B.comap (outerAutomorphismMap (standardSU F K hquad n))),
            P.pair.alpha.field=chi.field ⊔ cyclotomicField p ∧
            P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p ∧
            (p=2 → chi.field=cyclotomicField r ∧ P.pair.alpha.field=cyclotomicField r) := by
  obtain ⟨k, hkpos, hnative⟩ :=
    SourceUnitaryPublishedUniformConclusionR6.published_uniform_conclusion
      h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka hsep F K L hquad e hGrove p psi U hE2 n hn hq lam rho hrho hstairs c hc horbit hkcard hSU hKL hClassical input
  letI : NeZero k := ⟨hkpos.ne'⟩
  obtain ⟨horder, a, ha, hkp, hstable, hrank, t, htzero, htbound, htvalue, hnative⟩ := hnative
  refine ⟨k, hkpos, horder, a, ha, hkp, hstable, hrank, t, htzero, htbound, htvalue, ?_⟩
  dsimp only
  intro hOmega hLower chi hchi B _hnil hB
  obtain ⟨U0, eta0, hselect, _hEta, _hcenter, _hproper, _hbeta, _htrace,
      P, E, _hE, _hEtrace, hJoin, hR, hTwo⟩ := hnative hOmega hLower chi hchi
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
  refine ⟨Q, hQField.trans hJoin, hQField.trans hR, ?_⟩
  intro hp
  exact ⟨(hTwo hp).1, hQField.trans (hTwo hp).2⟩

end Feit.TypeAUnitaryUniformSourceR43
