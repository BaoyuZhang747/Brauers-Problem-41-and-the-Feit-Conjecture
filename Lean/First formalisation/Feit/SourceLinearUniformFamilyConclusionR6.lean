import Feit.SourceUniformLinearConclusionsR6
import Feit.SourceLinearCharacterIdentificationR6
import Feit.ActualScalarFamilyPointProfilesR6

/-! The original published Linear uniform source-family conclusion.
The SAME lambda, staircase sizes, exponent t and reduced conductor occur
in the hypothesis and conclusion. Actual constructor labels are proved
staircase; registered U/E2 derives the canonical equality. The complete
old same-witness subgroup/beta/full-Aut cover statement is retained, with
source-cover Brauer quantifiers before arbitrary original constituents.
No orbit condition, comparison, selected character, multiplicity, field or
automorphism supplement premise is introduced. Source: Proposition 6.2 uniform_staircases.tex10--30.
-/

noncomputable section
open scoped Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceLinearUniformFamilyConclusionR6
open NormalizedLinearSourceCharacterInterfaceR6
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
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan
    (actualLinearTorusCoordinates F L) U)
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

variable (rhoPublished : Irr (Matrix.GeneralLinearGroup (Fin (rank k a)) F))
  (hrhoPublished : rhoPublished=U.character (rank k a) (rank_pos ha) (linearScalarLabel F L p psi k hkp lam a ha hstable))

include hGL hE2 hrhoPublished hsep hlam hSL hKL hk hn hClassical in
theorem published_uniform_conclusion (input : ComplementConjugacyInputR3.PublishedInput) :
    letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a)) F) := (hClassical F (rank k a) hn).1
    letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a))) := (hClassical F (rank k a) hn).2
    ∀ (hOmega : BrauerRealisationInput (cover theta0))
      (hLower : BrauerRealisationInput (coverLower theta0 (linearUpper F k a) (linearEta F k a p))),
    SourceUniformConclusionR6.LinearConclusion F (rank k a) rhoPublished r p := by
  have he := SourceLinearCharacterIdentificationR6.original_staircase_eq h hb hJordan hGL F L p psi U hE2 (rank k a) (rank_pos ha) (linearScalarLabel F L p psi k hkp lam a ha hstable) rhoPublished hrhoPublished
    (ActualScalarFamilyPointProfilesR6.uniform_staircases F L p psi (scalarFrobenius F L) k lam hkp a ha hstable)
  rw [he]
  exact SourceUniformLinearConclusionsR6.uniform_conclusion h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka hsep
    F L p psi k hkp hk lam a ha hstable hSL t hlam hKL hClassical hn input

end Feit.SourceLinearUniformFamilyConclusionR6
