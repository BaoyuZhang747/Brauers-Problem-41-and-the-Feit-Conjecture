import Feit.SourceUnequalLinearConclusionsR6
import Feit.SourceLinearCharacterIdentificationR6
import Feit.ActualScalarFamilyPointProfilesR6

/-! The original published Linear unequal source-family conclusion.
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
namespace Feit.SourceLinearUnequalFamilyConclusionR6
open OrdinaryUnequalConstituentPairsR6 OrdinaryUniformSelectorGeometryR6
open SelectorStabilizerGeometryR2
open NormalizedLinearSourceCharacterInterfaceR6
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
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan
    (actualLinearTorusCoordinates F L) U)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hq : Odd (Nat.card F)) (lam : Lˣ)
  (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a)
  (hstable : Stable (scalarFrobenius F L) k lam)
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (t : ℤ) (hlam : (psi lam).val ^ ((Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)




local notation "rho" => linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbpos) p psi
  (linearScalarLabel F L p psi k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hstable)
local notation "totalProof" => SourceUnequalLinearMultiplicityOneR6.total_eta_multiplicity_one
  h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka
  F L p psi k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hab hstable
local notation "theta0" => OrdinarySelectedCharacterR6.selected Matrix.SpecialLinearGroup.toGL
  (Subgroup.subtype (linearUpper F k a b hab)) rho (linearEta F k a b hab p) totalProof
local notation "r" => Nat.gcd k (Nat.card F-1) / Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs

variable (rhoPublished : Irr (Matrix.GeneralLinearGroup (Fin (rank k a b)) F))
  (hrhoPublished : rhoPublished=U.character (rank k a b) (rank_pos ha hbpos) (linearScalarLabel F L p psi k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hstable))

include hGL hE2 hrhoPublished hsep hlam hSL hKL hClassical in
theorem published_unequal_conclusion (input : ComplementConjugacyInputR3.PublishedInput) :
    letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) := (hClassical F (rank k a b) (by have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab; omega)).1
    letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a b))) := (hClassical F (rank k a b) (by have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab; omega)).2
    ∀
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0
      (linearUpper F k a b hab) (linearEta F k a b hab p)))
    (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
    (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rhoPublished),
    ∃ (g : StandardLinearInductionR3.generalLinear F (rank k a b))
      (hselect : characterInnerProduct
        (linearPairEta F k a b hab p g : linearPairUpper F k a b hab g → ℂ)
        (chi.realization.representation.character ∘ (linearPairUpper F k a b hab g).subtype)=1),
      Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) ≤
        linearPairLower F k a b hab p g ∧
      linearPairLower F k a b hab p g < ⊤ ∧
      (∀ z : Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a b)) F),
        linearPairBeta F k a b hab p g chi hselect (centerInclusion _ _ z) /
          linearPairBeta F k a b hab p g chi hselect 1 = chi z.val / chi 1) ∧
      ∃ P : CyclotomicMatchedPairRealization
          (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) chi.realization (automorphisms chi),
        ∃ E : linearPairLower F k a b hab p g ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(E m).val,(E m).property.1⟩=m.val) ∧
          (∀ m, P.pair.alpha.character (E m)=linearPairBeta F k a b hab p g chi hselect m) ∧
          P.pair.alpha.field=chi.field ⊔ cyclotomicField p ∧
          P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p := by
  have he := SourceLinearCharacterIdentificationR6.original_staircase_eq h hb hJordan hGL F L p psi U hE2 (rank k a b) (rank_pos ha hbpos) (linearScalarLabel F L p psi k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hstable) rhoPublished hrhoPublished
    (ActualScalarFamilyPointProfilesR6.unequal_staircases F L p psi (scalarFrobenius F L) k lam (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) a b ha hbpos hstable)
  rw [he]
  exact SourceUnequalLinearConclusionsR6.unequal_conclusion h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka hsep
    F L p psi k hkp hq lam a b ha hbpos hab hstable hSL t hlam hKL hClassical input

end Feit.SourceLinearUnequalFamilyConclusionR6
