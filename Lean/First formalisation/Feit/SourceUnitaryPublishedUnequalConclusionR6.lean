import Feit.ActualScalarUnitaryUnequalConclusionR6
import Feit.SourceUnitaryCharacterIdentificationR6

/-! Consumer of the exact registered GU U/E2 contract2585a7f1 and the
derived SourceUnitaryCharacterIdentificationR6.
The original published GU unequal staircase branch preserves SAME e/psi,
actual source coordinate system, original rank/field guards and SAME M/beta,
full-automorphism cover and intersection trace. The fixed published formula
and actual componentwise staircase self-transpose derive the canonical
comparison. No canonical comparison, total1, field or supplement premise
is supplied. The geometric case hypothesis remains explicit.
Source: typea_assembly.tex22--63 and the exact uniform/unequal source cases. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUnitaryPublishedUnequalConclusionR6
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

include hGU hE2 hrho hstairs hc hd hne hgraph hSU hKL hClassical input hsep in
theorem published_unequal_conclusion :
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
  have he := SourceUnitaryCharacterIdentificationR6.original_staircase_eq
    h hb hJordan hGU F K L hquad e hGrove p psi U hE2 n (by omega) lam rho hrho hstairs
  rw [he]
  exact ActualScalarUnitaryUnequalConclusionR6.original_unequal_conclusion
    h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka hsep F K L hquad e p psi n hn lam hstairs z c d hc hd hne hgraph hSU hKL hClassical input

end Feit.SourceUnitaryPublishedUnequalConclusionR6
