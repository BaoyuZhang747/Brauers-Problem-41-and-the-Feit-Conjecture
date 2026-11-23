import Feit.SourceUniformUnitaryConclusionsR6
import Feit.SourceUnitaryCharacterIdentificationR6
import Feit.ActualScalarFamilyPointProfilesR6

/-! The original published Unitary uniform source-family conclusion.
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
namespace Feit.SourceUnitaryUniformFamilyConclusionR6
open NormalizedUnitarySourceCharacterInterfaceR6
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

variable (rhoPublished : Irr (standardGU F K hquad (rank k a)))
  (hrhoPublished : rhoPublished=U.character (rank k a) (rank_pos ha) (unitaryScalarLabel F L p psi k hkp lam a ha hstable))

include hGU hE2 hrhoPublished hsep hlam hSU hKL hk hn hClassical hq in
theorem published_uniform_conclusion (input : ComplementConjugacyInputR3.PublishedInput) :
    letI : Group.IsPerfect (standardSU F K hquad (rank k a)) := (hClassical F K hquad (rank k a) hn hq).1
    letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a)) := (hClassical F K hquad (rank k a) hn hq).2
    ∀ (hOmega : BrauerRealisationInput (cover theta0))
      (hLower : BrauerRealisationInput (coverLower theta0 (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p))),
    SourceUniformConclusionR6.UnitaryConclusion F K hquad (rank k a) rhoPublished r p := by
  have he := SourceUnitaryCharacterIdentificationR6.original_staircase_eq h hb hJordan hGU F K L hquad e hGrove p psi U hE2 (rank k a) (rank_pos ha) (unitaryScalarLabel F L p psi k hkp lam a ha hstable) rhoPublished hrhoPublished
    (ActualScalarFamilyPointProfilesR6.uniform_staircases F L p psi (inverseFrobenius F L) k lam hkp a ha hstable)
  rw [he]
  exact SourceUniformUnitaryConclusionsR6.uniform_conclusion h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka hsep
    F K L hquad e p psi k hkp hk lam a ha hstable hSU t hlam hKL hClassical hn hq input

end Feit.SourceUnitaryUniformFamilyConclusionR6
