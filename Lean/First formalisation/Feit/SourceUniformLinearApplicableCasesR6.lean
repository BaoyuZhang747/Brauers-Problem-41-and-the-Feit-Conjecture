import Feit.SourceUniformLinearDerivedCasesR6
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
namespace Feit.SourceUniformLinearApplicableCasesR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 OrdinaryUniformSelectorCoordinatesR6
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
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hk : 2 ≤ k) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (scalarFrobenius F L) k lam)
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (t : ℤ) (hlam : (psi lam).val ^ ((Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)
  (hn : 3 ≤ rank k a)

local notation "rho" => linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p psi
  (linearScalarLabel F L p psi k hkp lam a ha hstable)
local notation "totalProof" => SourceUniformLinearMultiplicityOneR6.total_eta_multiplicity_one
  h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka F L p psi k hkp lam a ha hstable
local notation "theta0" => OrdinarySelectedCharacterR6.selected Matrix.SpecialLinearGroup.toGL
  (Subgroup.subtype (linearUpper F k a)) rho (linearEta F k a p) totalProof
local notation "r" => Nat.gcd k (Nat.card F-1) / Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs

include hsep hlam hSL hKL hk hn hClassical in
theorem uniform_small_conclusion :
    letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a)) F) := (hClassical F (rank k a) hn).1
    letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a))) := (hClassical F (rank k a) hn).2
    ∀
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0 (linearUpper F k a) (linearEta F k a p)))
    (hrsmall : r ≤ 2),
    SourceUniformConclusionR6.LinearConclusion F (rank k a) rho r p := by
  have hg := hClassical F (rank k a) hn
  letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a)) F) := hg.1
  letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a))) := hg.2
  intro hOmega hLower hrsmall
  exact SourceUniformLinearDerivedCasesR6.uniform_small_conclusion
    h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka hsep F L p psi k hkp hk lam a ha hstable hSL t hlam hKL hn hOmega hLower hrsmall

include hsep hlam hSL hKL hk hn hClassical in
theorem uniform_one_conclusion :
    letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a)) F) := (hClassical F (rank k a) hn).1
    letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a))) := (hClassical F (rank k a) hn).2
    ∀
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0 (linearUpper F k a) (linearEta F k a p)))
    (haone : a = 1),
    SourceUniformConclusionR6.LinearConclusion F (rank k a) rho r p := by
  have hg := hClassical F (rank k a) hn
  letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a)) F) := hg.1
  letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a))) := hg.2
  intro hOmega hLower haone
  exact SourceUniformLinearDerivedCasesR6.uniform_one_conclusion
    h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka hsep F L p psi k hkp hk lam a ha hstable hSL t hlam hKL hn hOmega hLower haone

end Feit.SourceUniformLinearApplicableCasesR6
