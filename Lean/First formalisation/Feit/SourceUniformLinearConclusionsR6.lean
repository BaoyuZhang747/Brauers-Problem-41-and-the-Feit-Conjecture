import Feit.SourceUniformLinearGeneralAssemblyR6
import Feit.SourceUniformLinearGeneralBetaFieldsR6
import Feit.FiniteClassicalQuasisimplicityInputR6
import Feit.SourceStaircaseRankBoundsR6
import Feit.SourceUnequalFieldParametersR6

/-! The full original uniform GL all-constituent matched-pair and field
conclusion. The selected beta field is proved from the literal original
scalar value, and total1/selection are constructed internally. Actual target
group structure follows from the registered classical input and the original
numerical guards. Only the precise existing universal published inputs and
Brauer realization on the actual constructed covers remain explicit. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUniformLinearConclusionsR6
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
theorem uniform_conclusion (input : ComplementConjugacyInputR3.PublishedInput) :
    letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a)) F) := (hClassical F (rank k a) hn).1
    letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a))) := (hClassical F (rank k a) hn).2
    ∀ (hOmega : BrauerRealisationInput (cover theta0))
      (hLower : BrauerRealisationInput (coverLower theta0 (linearUpper F k a) (linearEta F k a p))),
    SourceUniformConclusionR6.LinearConclusion F (rank k a) rho r p := by
  have hg := hClassical F (rank k a) hn
  letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a)) F) := hg.1
  letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a))) := hg.2
  intro hOmega hLower
  have hp := OrdinarySelectedCharacterR6.selected_pairings
    Matrix.SpecialLinearGroup.toGL (Subgroup.subtype (linearUpper F k a)) rho
    (linearEta F k a p) totalProof
  have h0 : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL theta0 rho := hp.1.trans_ne one_ne_zero
  have hfield := SourceUniformLinearGeneralBetaFieldsR6.beta_field_eq
    h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka hsep
    F L p psi k hkp lam a ha hstable t hlam theta0 h0 hp.2 hk hSL input
  exact SourceUniformLinearGeneralAssemblyR6.conclusion_of_selected_beta_field
    h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka hsep
    F L p psi k hkp hk lam a ha hstable hSL t hlam hKL hn hOmega hLower hfield

end Feit.SourceUniformLinearConclusionsR6
