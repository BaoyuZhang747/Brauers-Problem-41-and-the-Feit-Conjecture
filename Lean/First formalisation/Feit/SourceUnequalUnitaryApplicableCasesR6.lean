import Feit.SourceUnequalUnitaryDerivedCasesR6
import Feit.FiniteClassicalQuasisimplicityInputR6
import Feit.SourceStaircaseRankBoundsR6
import Feit.SourceUnequalFieldParametersR6

/-! Actual source-case applicability with the classical group hypotheses
derived from the registered universal background inputs. The original
canonical character family and the existing a=1 or reduced-conductor<=2
case scope are retained. Uniform n>=3 remains an original source hypothesis;
unequal n>=4 and 2k-coprimality follow from the original numerical data.
No total multiplicity, perfectness or quotient simplicity is assumed for
the target group. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUnequalUnitaryApplicableCasesR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6 SourcePacketTwoColourR6
open FiniteUnitaryEigenKernelProfilesR3 OrdinaryUnequalSelectorCoordinatesR6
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
theorem unequal_small_conclusion :
    letI : Group.IsPerfect (standardSU F K hquad (rank k a b)) := (hClassical F K hquad (rank k a b) (by have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab; omega) (fun _ => SourceUnequalFieldParametersR6.card_gt_two F hq)).1
    letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a b)) := (hClassical F K hquad (rank k a b) (by have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab; omega) (fun _ => SourceUnequalFieldParametersR6.card_gt_two F hq)).2
    ∀
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0
      (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p)))
    (hrsmall : r ≤ 2),
    SourceUniformConclusionR6.UnitaryConclusion F K hquad (rank k a b) rho r p := by
  have hn : 3≤rank k a b := by
    have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab
    omega
  have hg := hClassical F K hquad (rank k a b) hn (fun _ => SourceUnequalFieldParametersR6.card_gt_two F hq)
  letI : Group.IsPerfect (standardSU F K hquad (rank k a b)) := hg.1
  letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a b)) := hg.2
  intro hOmega hLower hrsmall
  exact SourceUnequalUnitaryDerivedCasesR6.unequal_small_conclusion
    h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka hsep F K L hquad e p psi k h2kp lam a b ha hbpos hab hstable hSU t hlam hKL hn hOmega hLower hrsmall

end Feit.SourceUnequalUnitaryApplicableCasesR6
