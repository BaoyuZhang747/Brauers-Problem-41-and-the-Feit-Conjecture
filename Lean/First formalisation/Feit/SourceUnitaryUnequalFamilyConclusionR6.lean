import Feit.SourceUnequalUnitaryConclusionsR6
import Feit.SourceUnitaryCharacterIdentificationR6
import Feit.ActualScalarFamilyPointProfilesR6

/-! The original published Unitary unequal source-family conclusion.
The SAME lambda, staircase sizes, exponent t and reduced conductor occur
in the hypothesis and conclusion. Actual constructor labels are proved
staircase; registered U/E2 derives the canonical equality. The complete
old same-witness subgroup/beta/full-Aut cover statement is retained, with
source-cover Brauer quantifiers before arbitrary original constituents.
No orbit condition, comparison, selected character, multiplicity, field or
automorphism supplement premise is introduced. Source: Proposition 6.1 unequal_staircases.tex12--38.
-/

noncomputable section
open scoped Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUnitaryUnequalFamilyConclusionR6
open OrdinaryUnequalConstituentPairsR6 OrdinaryUniformSelectorGeometryR6
open SelectorStabilizerGeometryR2
open NormalizedUnitarySourceCharacterInterfaceR6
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

variable (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hq : Odd (Nat.card F)) (lam : Lˣ)
  (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a)
  (hstable : Stable (inverseFrobenius F L) k lam)
  (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a b)))
  (t : ℤ) (hlam : (psi lam).val ^ (-(Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.UnitaryQuasisimplicityInput)




local notation "rho" => unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbpos) p psi
  (unitaryScalarLabel F L p psi k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hstable)
local notation "totalProof" => SourceUnequalUnitaryMultiplicityR6.total_multiplicity_one
  h hb ht hs hdual homega hmon hJordan hGUunip hKostka
  F K L hquad e p psi k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hab hstable hGU
local notation "theta0" => SourceUnitaryEveryMatchedCasesR6.unequalSelected
  h hb hJordan hGU F K L hquad e p psi k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hab hstable totalProof
local notation "r" => Nat.gcd k (Nat.card F+1) / Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs

variable (rhoPublished : Irr (standardGU F K hquad (rank k a b)))
  (hrhoPublished : rhoPublished=U.character (rank k a b) (rank_pos ha hbpos) (unitaryScalarLabel F L p psi k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hstable))

include hGU hE2 hrhoPublished hsep hlam hSU hKL hClassical in
theorem published_unequal_conclusion (input : ComplementConjugacyInputR3.PublishedInput) :
    letI : Group.IsPerfect (standardSU F K hquad (rank k a b)) := (hClassical F K hquad (rank k a b) (by have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab; omega) (fun _ => SourceUnequalFieldParametersR6.card_gt_two F hq)).1
    letI : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad (rank k a b)) := (hClassical F K hquad (rank k a b) (by have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab; omega) (fun _ => SourceUnequalFieldParametersR6.card_gt_two F hq)).2
    ∀
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0
      (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p)))
    (chi : Irr (standardSU F K hquad (rank k a b)))
    (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a b)) chi rhoPublished),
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
  have he := SourceUnitaryCharacterIdentificationR6.original_staircase_eq h hb hJordan hGU F K L hquad e hGrove p psi U hE2 (rank k a b) (rank_pos ha hbpos) (unitaryScalarLabel F L p psi k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hstable) rhoPublished hrhoPublished
    (ActualScalarFamilyPointProfilesR6.unequal_staircases F L p psi (inverseFrobenius F L) k lam (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) a b ha hbpos hstable)
  rw [he]
  exact SourceUnequalUnitaryConclusionsR6.unequal_conclusion h hb ht hs hdual homega hmon hJordan hGU hGUunip hKostka hsep
    F K L hquad e p psi k hkp hq lam a b ha hbpos hab hstable hSU t hlam hKL hClassical input

end Feit.SourceUnitaryUnequalFamilyConclusionR6
