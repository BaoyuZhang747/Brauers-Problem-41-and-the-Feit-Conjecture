import Feit.SourceUniformUnitaryGeneralAssemblyR6
import Feit.SourceUniformUnitaryGeneralBetaFieldsR6
import Feit.FiniteClassicalQuasisimplicityInputR6
import Feit.SourceStaircaseRankBoundsR6
import Feit.SourceUnequalFieldParametersR6

/-! The full original uniform GU all-constituent matched-pair and field
conclusion. The selected beta field is proved from the literal original
scalar value, retaining the original unitary embedding and derived rational
sign. Total1/selection are constructed internally, and target group structure
follows from the registered classical input and original numerical guards.
Only precise existing published inputs and actual-cover Brauer inputs remain. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUniformUnitaryConclusionsR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open FiniteUnitaryEigenKernelProfilesR3 OrdinaryUniformSelectorCoordinatesR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open SourceUnitaryMatchedCasesR6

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

variable (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hk : 2 ≤ k) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (inverseFrobenius F L) k lam)
  (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a)))
  (t : ℤ) (hlam : (psi lam).val ^ (-(Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)
  (hn : 3 ≤ rank k a)
  (hq : rank k a=3 → 2<Nat.card F)

local notation "rho" => unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p psi
  (unitaryScalarLabel F L p psi k hkp lam a ha hstable)
local notation "totalProof" => SourceUniformUnitaryMultiplicityR6.total_multiplicity_one
  h hb ht hs hdual homega hmon hJordan hGUunip hKostka
  F K L hquad e p psi k hkp lam a ha hstable hGU
local notation "theta0" => SourceUnitaryEveryMatchedCasesR6.uniformSelected
  h hb hJordan hGU F K L hquad e p psi k hkp lam a ha hstable totalProof
local notation "r" => Nat.gcd k (Nat.card F+1) / Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs

include hsep hlam hSU hKL hk hn hClassical hq in
theorem uniform_conclusion (input : ComplementConjugacyInputR3.PublishedInput) :
    letI : Group.IsPerfect (standardSU F K hquad (rank k a)) := (hClassical F K hquad (rank k a) hn hq).1
    letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a)) := (hClassical F K hquad (rank k a) hn hq).2
    ∀ (hOmega : BrauerRealisationInput (cover theta0))
      (hLower : BrauerRealisationInput (coverLower theta0 (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p))),
    SourceUniformConclusionR6.UnitaryConclusion F K hquad (rank k a) rho r p := by
  have hg := hClassical F K hquad (rank k a) hn hq
  letI : Group.IsPerfect (standardSU F K hquad (rank k a)) := hg.1
  letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a)) := hg.2
  intro hOmega hLower
  have hp := OrdinarySelectedCharacterR6.selected_pairings
    (toGU F K hquad (rank k a)) (Subgroup.subtype (unitaryUpper F K hquad k a)) rho
    (unitaryEta F K hquad k a p) totalProof
  have h0 : Irr.LiesAbove (toGU F K hquad (rank k a)) theta0 rho := by
    change _ ≠ 0
    rw [hp.1]
    exact one_ne_zero
  have hfield := SourceUniformUnitaryGeneralBetaFieldsR6.beta_field_eq
    h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka hsep
    F K L hquad e p psi k hkp lam a ha hstable t hlam theta0 h0 hp.2 hk hSU input
  exact SourceUniformUnitaryGeneralAssemblyR6.conclusion_of_selected_beta_field
    h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka hsep
    F K L hquad e p psi k hkp hk lam a ha hstable hSU t hlam hKL hn hOmega hLower hfield

end Feit.SourceUniformUnitaryConclusionsR6
