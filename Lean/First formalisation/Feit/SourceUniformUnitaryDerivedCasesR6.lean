import Feit.SourceUniformUnitaryMultiplicityR6
import Feit.SourceUnitaryEveryMatchedCasesR6

/-! The actual all-constituent manuscript conclusion in the uniform a=1 and
reduced-conductor<=2 GU/SU cases. Total eta multiplicity one is derived by
the direct original-character calculation. The source theta and its two
exact Brauer covers are fixed before quantifying over every original SU
constituent. No total1, selected constituent or beta-field premise remains. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUniformUnitaryDerivedCasesR6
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
  [Group.IsPerfect (standardSU F K hquad (rank k a))]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a))]
  (hn : 3 ≤ rank k a)

local notation "rho" => unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p psi
  (unitaryScalarLabel F L p psi k hkp lam a ha hstable)
local notation "totalProof" => SourceUniformUnitaryMultiplicityR6.total_multiplicity_one
  h hb ht hs hdual homega hmon hJordan hGUunip hKostka
  F K L hquad e p psi k hkp lam a ha hstable hGU
local notation "theta0" => SourceUnitaryEveryMatchedCasesR6.uniformSelected
  h hb hJordan hGU F K L hquad e p psi k hkp lam a ha hstable totalProof
local notation "r" => Nat.gcd k (Nat.card F+1) / Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs

include hsep hlam hSU hKL hk hn in
theorem uniform_small_conclusion
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0
      (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p)))
    (hrsmall : r ≤ 2) :
    SourceUniformConclusionR6.UnitaryConclusion F K hquad (rank k a) rho r p := by
  intro chi hAbove
  exact SourceUnitaryEveryMatchedCasesR6.uniform_small_constituent_conclusion
    h hb hJordan hGU hsep F K L hquad e p psi k hkp hk lam a ha hstable
    totalProof hSU t hlam hKL hn hOmega hLower chi hAbove hrsmall

include hsep hlam hSU hKL hk hn in
theorem uniform_one_conclusion
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0
      (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p)))
    (haone : a = 1) :
    SourceUniformConclusionR6.UnitaryConclusion F K hquad (rank k a) rho r p := by
  intro chi hAbove
  exact SourceUnitaryEveryMatchedCasesR6.uniform_one_constituent_conclusion
    h hb hJordan hGU hsep F K L hquad e p psi k hkp hk lam a ha hstable
    totalProof hSU t hlam hKL hn hOmega hLower chi hAbove haone

end Feit.SourceUniformUnitaryDerivedCasesR6
