import Feit.SourceUnequalLinearGeneralAssemblyR6
import Feit.SourceUnequalLinearGeneralBetaFieldsR6
import Feit.FiniteClassicalQuasisimplicityInputR6
import Feit.SourceStaircaseRankBoundsR6
import Feit.SourceUnequalFieldParametersR6

/-! Full canonical unequal linear conclusion at the original source data.
Total1, the actual beta field and numerical target group applicability are
derived internally. The SAME original conjugator, subgroup and beta retain
whole-center containment, normalized restrictions and both matched fields.
Canonical geometric-label/finite-stable qualification remains explicit in
the source registration; no new target-value or field premise is introduced. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUnequalLinearConclusionsR6
open OrdinaryUnequalConstituentPairsR6 OrdinaryUniformSelectorGeometryR6
open SelectorStabilizerGeometryR2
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
theorem unequal_conclusion (input : ComplementConjugacyInputR3.PublishedInput) :
    letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) := (hClassical F (rank k a b) (by have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab; omega)).1
    letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a b))) := (hClassical F (rank k a b) (by have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab; omega)).2
    ∀
    (hOmega : BrauerRealisationInput (cover theta0))
    (hLower : BrauerRealisationInput (coverLower theta0
      (linearUpper F k a b hab) (linearEta F k a b hab p)))
    (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
    (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho),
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
  letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) := (hClassical F (rank k a b) (by have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab; omega)).1
  letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a b))) := (hClassical F (rank k a b) (by have h4 := SourceStaircaseRankBoundsR6.unequal_rank_ge_four (NeZero.pos k) hbpos hab; omega)).2
  intro hOmega hLower chi hAbove
  have hp := OrdinarySelectedCharacterR6.selected_pairings
    Matrix.SpecialLinearGroup.toGL (Subgroup.subtype (linearUpper F k a b hab)) rho
    (linearEta F k a b hab p) totalProof
  have h0 : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL theta0 rho := hp.1.trans_ne one_ne_zero
  have hfield := SourceUnequalLinearGeneralBetaFieldsR6.beta_field_eq
    h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka hsep
    F L p psi k hkp hq lam a b ha hbpos hab hstable t hlam theta0 h0 hp.2 hSL input
  exact SourceUnequalLinearGeneralAssemblyR6.centered_matched_of_selected_beta_field
    h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka hsep
    F L p psi k h2kp lam a b ha hbpos hab hstable hSL t hlam hKL
    hOmega hLower chi hAbove hfield

end Feit.SourceUnequalLinearConclusionsR6
