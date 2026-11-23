import Feit.SourceUnequalLinearDerivedCasesR6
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
namespace Feit.SourceUnequalLinearApplicableCasesR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6 SourcePacketTwoColourR6
open FiniteMatrixPrimaryOrbitsR3 OrdinaryUnequalSelectorCoordinatesR6
open SourceLinearMatchedCasesR6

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
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hq : Odd (Nat.card F)) (lam : Lˣ)
  (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (t : ℤ) (hlam : (psi lam).val ^ ((Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)

local notation "h2kp" => SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp

local notation "rho" => linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbpos) p psi
  (linearScalarLabel F L p psi k h2kp lam a b ha hbpos hstable)
local notation "totalProof" => SourceUnequalLinearMultiplicityOneR6.total_eta_multiplicity_one
  h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka
  F L p psi k h2kp lam a b ha hbpos hab hstable
local notation "theta0" => OrdinarySelectedCharacterR6.selected Matrix.SpecialLinearGroup.toGL
  (Subgroup.subtype (linearUpper F k a b hab)) rho (linearEta F k a b hab p) totalProof
local notation "r" => Nat.gcd k (Nat.card F-1) / Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs

include hsep hlam hSL hKL hClassical in
theorem unequal_small_conclusion :
    letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) := (hClassical F (rank k a b) (by have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab; omega)).1
    letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a b))) := (hClassical F (rank k a b) (by have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab; omega)).2
    ∀
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0
      (linearUpper F k a b hab) (linearEta F k a b hab p)))
    (hrsmall : r ≤ 2),
    SourceUniformConclusionR6.LinearConclusion F (rank k a b) rho r p := by
  have hn : 3≤rank k a b := by
    have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab
    omega
  have hg := hClassical F (rank k a b) hn
  letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) := hg.1
  letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a b))) := hg.2
  intro hOmega hLower hrsmall
  exact SourceUnequalLinearDerivedCasesR6.unequal_small_conclusion
    h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka hsep F L p psi k h2kp lam a b ha hbpos hab hstable hSL t hlam hKL hOmega hLower hrsmall

end Feit.SourceUnequalLinearApplicableCasesR6
