import Feit.SourceUnequalUnitaryGeneralAssemblyR6
import Feit.SourceUnequalUnitaryGeneralBetaFieldsR6
import Feit.FiniteClassicalQuasisimplicityInputR6
import Feit.SourceStaircaseRankBoundsR6
import Feit.SourceUnequalFieldParametersR6

/-! Full canonical unequal unitary conclusion at the original source data.
Total1, the actual beta field and numerical target group applicability are
derived internally. The SAME original conjugator, subgroup and beta retain
whole-center containment, normalized restrictions and both matched fields.
Canonical geometric-label/finite-stable qualification remains explicit in
the source registration; no new target-value or field premise is introduced. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUnequalUnitaryConclusionsR6
open OrdinaryUnequalConstituentPairsR6 OrdinaryUniformSelectorGeometryR6
open SelectorStabilizerGeometryR2
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6 SourcePacketTwoColourR6
open FiniteUnitaryEigenKernelProfilesR3 OrdinaryUnequalSelectorCoordinatesR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SourceUnitaryMatchedCasesR6 StandardUnitaryDeterminantQuotientR3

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
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)

local instance (n : ℕ) : Finite (standardGU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hq : Odd (Nat.card F)) (lam : Lˣ)
  (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a b)))
  (t : ℤ) (hlam : (psi lam).val ^ (-(Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)

local notation "h2kp" => SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp


local notation "rho" => unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbpos) p psi
  (unitaryScalarLabel F L p psi k h2kp lam a b ha hbpos hstable)
local notation "totalProof" => SourceUnequalUnitaryMultiplicityR6.total_multiplicity_one
  h hb ht hs hdual homega hmon hJordan hGUunip hKostka
  F K L hquad e p psi k h2kp lam a b ha hbpos hab hstable hGU
local notation "theta0" => SourceUnitaryEveryMatchedCasesR6.unequalSelected
  h hb hJordan hGU F K L hquad e p psi k h2kp lam a b ha hbpos hab hstable totalProof
local notation "r" => Nat.gcd k (Nat.card F+1) / Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs

include hsep hlam hSU hKL hClassical in
theorem unequal_conclusion (input : ComplementConjugacyInputR3.PublishedInput) :
    letI : Group.IsPerfect (standardSU F K hquad (rank k a b)) := (hClassical F K hquad (rank k a b) (by have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab; omega) (fun _ => SourceUnequalFieldParametersR6.card_gt_two F hq)).1
    letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a b)) := (hClassical F K hquad (rank k a b) (by have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab; omega) (fun _ => SourceUnequalFieldParametersR6.card_gt_two F hq)).2
    ∀
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0
      (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p)))
    (chi : Irr (standardSU F K hquad (rank k a b)))
    (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a b)) chi rho),
    ∃ (g : standardGU F K hquad (rank k a b))
      (hselect : characterInnerProduct
        (unitaryPairEta F K hquad k a b hab p g : unitaryPairUpper F K hquad k a b hab g → ℂ)
        (chi.realization.representation.character ∘ (unitaryPairUpper F K hquad k a b hab g).subtype)=1),
      Subgroup.center (standardSU F K hquad (rank k a b)) ≤
        unitaryPairLower F K hquad k a b hab p g ∧
      unitaryPairLower F K hquad k a b hab p g < ⊤ ∧
      (∀ z : Subgroup.center (standardSU F K hquad (rank k a b)),
        unitaryPairBeta F K hquad k a b hab p g chi hselect (centerInclusion _ _ z) /
          unitaryPairBeta F K hquad k a b hab p g chi hselect 1 = chi z.val / chi 1) ∧
      ∃ P : CyclotomicMatchedPairRealization
          (standardSU F K hquad (rank k a b)) chi.realization (automorphisms chi),
        ∃ E : unitaryPairLower F K hquad k a b hab p g ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
          (∀ m, P.pair.alpha.character (E m)=unitaryPairBeta F K hquad k a b hab p g chi hselect m) ∧
          P.pair.alpha.field=chi.field ⊔ cyclotomicField p ∧
          P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p := by
  have hn : 3≤rank k a b := by
    have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab
    omega
  letI : Group.IsPerfect (standardSU F K hquad (rank k a b)) := (hClassical F K hquad (rank k a b) (by have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab; omega) (fun _ => SourceUnequalFieldParametersR6.card_gt_two F hq)).1
  letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a b)) := (hClassical F K hquad (rank k a b) (by have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab; omega) (fun _ => SourceUnequalFieldParametersR6.card_gt_two F hq)).2
  intro hOmega hLower chi hAbove
  have hp := OrdinarySelectedCharacterR6.selected_pairings
    (toGU F K hquad (rank k a b)) (Subgroup.subtype (unitaryUpper F K hquad k a b hab)) rho
    (unitaryEta F K hquad k a b hab p) totalProof
  have h0 : Irr.LiesAbove (toGU F K hquad (rank k a b)) theta0 rho := by
    change _ ≠ 0
    rw [hp.1]
    exact one_ne_zero
  have hfield := SourceUnequalUnitaryGeneralBetaFieldsR6.beta_field_eq
    h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka hsep
    F K L hquad e p psi k hkp hq lam a b ha hbpos hab hstable t hlam theta0 h0 hp.2 hSU input
  exact SourceUnequalUnitaryGeneralAssemblyR6.centered_matched_of_selected_beta_field
    h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka hsep
    F K L hquad e p psi k h2kp lam a b ha hbpos hab hstable hSU t hlam hKL hn
    hOmega hLower chi hAbove hfield

end Feit.SourceUnequalUnitaryConclusionsR6
